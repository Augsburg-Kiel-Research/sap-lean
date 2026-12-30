/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsFixedValid

@[expose] public section

/-! The comparison fixes its cells first and exposes a fresh bit after
each acceptance. It loses at most twice the total profit bound. -/

namespace SAP.Cells.Fixed.Config
open Game Planner Trace Finset

variable {ι : Type} {I : Instance ι} {m k : ℕ} (C : Config I m k)
    (f : ι → Option (Fin k))

abbrev means := scale I C.width C.n f

theorem means_eq {i : ι} {c : Fin k} (h : f i = some c) : C.means f i = C.z i c := by
  rw [means,scale,h]
  rfl

def follow : List ι → C.State → ℚ → (ι → Bool) → ℚ
  | [], s, v, _ => v + C.terminal s
  | _::xs, none, v, bits => follow xs none v bits
  | i::xs, some q, v, bits =>
    match f i with
    | none => follow xs (some q) v bits
    | some c => follow xs (C.next q.val i c (bits i)) (v+I.profit i) bits

theorem follow_lower (xs : List ι) (s : C.State) (v : ℚ) (bits : ι → Bool) :
    v-C.U ≤ C.follow f xs s v bits := by
  induction xs generalizing s v with
  | nil =>
    cases s with
    | none => simp [follow,terminal,sub_eq_add_neg]
    | some r =>
      have h := mul_nonneg (Nat.cast_nonneg (α := ℚ) C.T.ids.length) C.price
      change v-C.U ≤ v+0
      unfold U
      linarith
  | cons i xs ih =>
    cases s with
    | none => exact ih _ _
    | some r =>
      rw [follow]
      cases f i with
      | none => exact ih _ _
      | some c => exact le_trans (by linarith [I.profit_nonneg i]) (ih _ (v+I.profit i))

variable [Fintype ι] [DecidableEq ι]

theorem replay (hf : ∀ i c, f i = some c → C.allowed i c = true)
    (xs : List ι) (hn : xs.Nodup) (S : Finset ι) (hs : ∀ i ∈ xs, i ∈ S)
    (s : C.State) (h : History ι k) (v : ℚ) :
    Replay (C.means f) S (C.tree xs s h v) (C.follow f xs s v) := by
  induction xs generalizing S s h v with
  | nil =>
    change Replay _ _ (.leaf h (v+C.terminal s)) (fun _ => v+C.terminal s)
    exact .leaf
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hs' (j : ι) (hj : j ∈ xs) := hs j (List.mem_cons_of_mem _ hj)
    rw [tree,stages,List.map_cons,game]
    cases s with
    | none =>
      rw [stage]
      apply replay_fixed
      have hx : C.follow f (i::xs) none v = C.follow f xs none v := by
        funext bits
        rfl
      rw [hx,add_zero]
      exact ih hn S hs' none h v
    | some q =>
      rw [stage]
      cases he : f i with
      | none =>
        apply replay_option List.mem_cons_self
        apply replay_fixed
        have hx : C.follow f (i::xs) (some q) v = C.follow f xs (some q) v := by
          funext bits
          simp [follow,he]
        rw [hx,add_zero]
        exact ih hn S hs' _ _ _
      | some c =>
        have hc : C.accept q.val i c ∈ fixed 0 (some q) id :: C.choices q.val i :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,List.mem_filter.mpr
            ⟨List.mem_finRange c,hf i c he⟩,rfl⟩)
        apply replay_option hc
        have hx : C.follow f (i::xs) (some q) v =
            (fun bits => C.follow f xs (C.next q.val i c (bits i)) (v+I.profit i) bits) := by
          funext bits
          simp [follow,he]
        rw [hx]
        apply replay_task (g := fun b => C.follow f xs (C.next q.val i c b) (v+I.profit i))
          (hs i List.mem_cons_self) (C.means_eq f he).symm
        exact fun _ => ih hn (S.erase i) (fun j hj => mem_erase.mpr
          ⟨fun e => hi (e ▸ hj),hs' j hj⟩) _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem prefix_checked (bits : ι → Bool) (later earlier : List ι)
    (h : checked C.d C.η C.n (C.T.trace f (C.means f) bits (later ++ earlier))) :
    checked C.d C.η C.n (C.T.trace f (C.means f) bits earlier) := by
  induction later with
  | nil => exact h
  | cons i xs ih =>
    rw [List.cons_append,Schedule.trace] at h
    apply ih
    cases he : f i with
    | none => rw [he] at h; exact h
    | some c => rw [he] at h; exact And.left h

omit [Fintype ι] in
theorem follow_success (bits : ι → Bool)
    (hcheck : checked C.d C.η C.n (C.T.trace f (C.means f) bits C.T.ids))
    (xs earlier : List ι) (hids : xs.reverse ++ earlier = C.T.ids)
    (hn : xs.Nodup) (v : ℚ) (q : RecordState.State C.n m k)
    (hq : q.val = record C.d (C.T.trace f (C.means f) bits earlier)) :
    C.follow f xs (some q) v bits =
      v + ∑ i ∈ xs.toFinset, if (f i).isSome then I.profit i else 0 := by
  induction xs generalizing earlier q v with
  | nil => simp [follow,terminal]
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hids
    rw [List.toFinset_cons,sum_insert (by simpa using hi),follow]
    have hs : (i::earlier).Pairwise (fun i j => C.T.first j ≤ C.T.first i) :=
      (List.pairwise_append.mp (hids.symm ▸ C.T.sorted)).2.1
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
    cases he : f i with
    | none =>
      simpa only [Option.isSome_none,Bool.false_eq_true,ite_false,zero_add] using
        ih (i::earlier) hids hn v q (by simpa [Schedule.trace,he] using hq)
    | some c =>
      let as := C.T.trace f (C.means f) bits earlier
      let a := C.arrival i c (bits i)
      have ht' : atMost a.start as := C.T.starts_before f _ _ _ _ ht
      have ho : Ordered m as := C.T.ordered f _ _ _ hs
      have hh := C.admit_spec (a := a) ht' ho (C.T.length i) (C.T.ends i)
      have heq : C.T.trace f (C.means f) bits (i::earlier) = a::as := by
        rw [Schedule.trace,he]
        change C.T.action (C.means f) bits i c :: as = a::as
        rw [Schedule.action,C.means_eq f he]
        rfl
      have hc := C.prefix_checked f bits xs.reverse (i::earlier) (hids.symm ▸ hcheck)
      rw [heq,checked] at hc
      have hn' := mt hh.1.mp (not_not.mpr hc.2)
      obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp hn'
      have hnext : C.next q.val i c (bits i) = some r := by rw [next,hq]; exact hr
      have hr' := (hh.2 _ hr).1
      simp only [hnext]
      simpa only [Option.isSome_some,ite_true,add_assoc] using
        ih (i::earlier) hids hn (v+I.profit i) r (by rw [heq]; exact hr')

omit [DecidableEq ι] in
theorem ids_length : C.T.ids.length = Fintype.card ι := by
  classical
  have he : C.T.ids.toFinset = univ := by ext; simp [C.T.all]
  rw [← List.toFinset_card_of_nodup C.T.nodup,he,card_univ]

theorem follows {x : ι → Fin k → ℚ}
    (allow : ∀ i c, 0 < x i c → C.allowed i c = true) :
    Follows C.T C.width x C.η 0 C.U C.N (C.tree C.T.ids.reverse C.initial [] 0) := by
  intro f hf
  have hn : C.T.ids.reverse.Nodup := by simpa using C.T.nodup
  have he : C.T.ids.reverse.toFinset = univ := by ext; simp [C.T.all]
  refine ⟨C.follow f C.T.ids.reverse C.initial 0,
    C.replay f (fun i c hi => allow i c (hf i c hi)) _ hn _ (fun _ _ => mem_univ _) _ _ _,?_,?_⟩
  · intro bits
    have hu : I.value (assigned f) ≤ C.U := by
      have hp (i : ι) (hi : i ∈ assigned f) : I.profit i ≤ C.P := by
        obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
        have h := allow i c (hf i c hc)
        simp [allowed] at h
        exact h.2.1
      refine (sum_le_sum hp).trans ?_
      rw [sum_const,nsmul_eq_mul,U,ids_length]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) C.price
    exact (show 0 + I.value (assigned f) - 2*C.U ≤ 0-C.U by linarith).trans
      (C.follow_lower f _ _ _ _)
  · intro bits hc
    have hb := C.follow_success f bits hc C.T.ids.reverse [] (by simp) hn 0
      ⟨fun _ => RecordState.empty,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩ rfl
    rw [he] at hb
    rw [Instance.value,assigned,sum_filter]
    exact hb.symm.le

def executePath :=
  plan C.η (C.U/(Scale.padded C.η C.N)^4) C.terminal C.states
    (C.stages C.T.ids.reverse) C.initial [] 0 (fun _ => 1)

/-- The only comparison hypotheses are the permitted pairs and the
guessed upper bound on task profits. -/
theorem fixed_value {x : ι → Fin k → ℚ}
    (A : Fractional I C.width C.η x)
    (allow : ∀ i c, 0 < x i c → C.allowed i c = true)
    (hp : C.P ≤ fractionalValue I x)
    (hi : Fintype.card ι ≤ C.N) (hk : k ≤ C.N) :
    (1-11*C.η)*fractionalValue I x ≤ returned C.ok 0 C.executePath := by
  have hu : 0 ≤ C.U := mul_nonneg (Nat.cast_nonneg _) C.price
  have hb : C.U ≤ C.N * fractionalValue I x := by
    rw [U,C.ids_length]
    exact mul_le_mul (by exact_mod_cast hi) hp C.price (by positivity)
  have he := estimate C.T A C.accuracy C.upper C.padded C.slots hi (by simpa using hk)
    hu hb C.covered C.valid (C.follows allow)
  rw [zero_add] at he
  exact he

end SAP.Cells.Fixed.Config
