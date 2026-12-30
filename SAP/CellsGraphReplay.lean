/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGraphRoute

@[expose] public section

/-! A prescribed path and supported integral assignment can be
followed through all actual legal menus. -/
namespace SAP.Cells.Graph
open Game Planner Trace Finset Fixed.Config

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ}
    (C : Fixed.Config I m k) (G : Graph ι σ E k)
    (path : ι → E) (f : ι → Option (Fin k))
    [Fintype ι] [DecidableEq ι]

theorem replay (hf : ∀ i c, f i = some c → C.allowed i c = true ∧ G.allowed (path i) c = true)
    (xs : List ι) (hn : xs.Nodup) (S : Finset ι) (hs : ∀ i ∈ xs, i ∈ S)
    (s : State C σ) (h : W ι E k) (v : ℚ)
    (hr : ∀ p, s = some p → G.routed path xs p.1)
    (hc : xs.Pairwise (compatible C G path f))
    (hfree : free C G path xs s) :
    Replay (C.means f) S (tree C G xs s h v) (follow C G path f xs s v) := by
  induction xs generalizing S s h v with
  | nil =>
    change Replay _ _ (.leaf h (v+terminal C s)) (fun _ => v+terminal C s)
    exact .leaf
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hcomp,hc⟩ := List.pairwise_cons.mp hc
    have hs' (j : ι) (hj : j ∈ xs) := hs j (List.mem_cons_of_mem _ hj)
    rw [tree,stages,List.map_cons,game]
    cases s with
    | none =>
      rw [stage]
      apply replay_fixed
      have hx : follow C G path f (i::xs) none v = follow C G path f xs none v := by
        funext bits
        rfl
      rw [hx,add_zero]
      exact ih hn S hs' none h v (by simp) hc (by simp [free])
    | some p =>
      obtain ⟨u,q⟩ := p
      obtain ⟨he,hroute⟩ := hr _ rfl
      have hall := List.mem_filter.mpr ⟨he,hfree _ rfl i List.mem_cons_self⟩
      rw [stage]
      cases ha : f i with
      | none =>
        have hb : skip C G q (path i) ∈ stop C :: actions C G q i u :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨path i,hall,List.mem_cons_self⟩)
        apply replay_option hb
        apply replay_fixed
        have hx : follow C G path f (i::xs) (some (u,q)) v =
            follow C G path f xs (some (G.dst (path i),q)) (v + -G.loss (path i)) := by
          funext bits
          simp [follow,ha]
        rw [hx]
        exact ih hn S hs' _ _ _ (by rintro p h; cases h; exact hroute) hc
          (by rintro p h; cases h; exact fun j hj => hfree _ rfl j (List.mem_cons_of_mem _ hj))
      | some c =>
        have hb : take C G q.val (path i) i c ∈ stop C :: actions C G q i u :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨path i,hall,
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,List.mem_filter.mpr
              ⟨List.mem_finRange c,by simp [(hf i c ha).1,(hf i c ha).2]⟩,rfl⟩)⟩)
        apply replay_option hb
        have hx : follow C G path f (i::xs) (some (u,q)) v =
            (fun bits => follow C G path f xs (takeNext C G q.val (path i) i c (bits i))
              (v+(I.profit i-G.loss (path i))) bits) := by
          funext bits
          simp [follow,ha]
        rw [hx]
        apply replay_task (g := fun b => follow C G path f xs (takeNext C G q.val (path i) i c b)
          (v+(I.profit i-G.loss (path i)))) (hs i List.mem_cons_self) (C.means_eq f ha).symm
        intro b
        apply ih hn (S.erase i) (fun j hj => mem_erase.mpr ⟨fun e => hi (e ▸ hj),hs' j hj⟩)
          _ _ _ _ hc (next_free C G path f i xs c ha hcomp (u,q) hfree b)
        intro r h'
        simp only [takeNext,Option.map_eq_some_iff] at h'
        obtain ⟨_,_,rfl⟩ := h'
        exact hroute

omit [Fintype ι] in
theorem follow_success (bits : ι → Bool)
    (hcheck : checked C.d C.η C.n (C.T.trace f (C.means f) bits C.T.ids))
    (xs earlier : List ι) (hids : xs.reverse ++ earlier = C.T.ids)
    (hn : xs.Nodup) (v : ℚ) (u : σ) (q : RecordState.State C.n m k)
    (hq : q.val = record C.d (C.T.trace f (C.means f) bits earlier)) :
    follow C G path f xs (some (u,q)) v bits =
      v - charge G path xs + ∑ i ∈ xs.toFinset, if (f i).isSome then I.profit i else 0 := by
  induction xs generalizing earlier q v u with
  | nil => simp [follow,terminal,charge]
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hids
    rw [List.toFinset_cons,sum_insert (by simpa using hi),follow]
    have hs : (i::earlier).Pairwise (fun i j => C.T.first j ≤ C.T.first i) :=
      (List.pairwise_append.mp (hids.symm ▸ C.T.sorted)).2.1
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
    cases he : f i with
    | none =>
      have h := ih (i::earlier) hids hn (v + -G.loss (path i)) (G.dst (path i)) q
        (by simpa [Schedule.trace,he] using hq)
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false,zero_add,charge,List.map_cons,
        List.sum_cons,Function.comp_apply] at h ⊢
      linarith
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
      have h := ih (i::earlier) hids hn (v+(I.profit i-G.loss (path i))) (G.dst (path i)) r
        (by rw [heq]; exact hr')
      simp only [takeNext,hnext,Option.map_some,Option.isSome_some,ite_true,charge,List.map_cons,
        List.sum_cons,Function.comp_apply] at h ⊢
      linarith

theorem follows {x : ι → Fin k → ℚ}
    (allow : ∀ i c, 0 < x i c → C.allowed i c = true ∧ G.allowed (path i) c = true)
    (route : G.routed path C.T.ids.reverse G.start)
    (comp : C.T.ids.reverse.Pairwise (fun i j => ∀ c, 0 < x i c → C.T.last i < G.limit (path j) c)) :
    Follows C.T C.width x C.η (-charge G path C.T.ids.reverse) C.U C.N
      (tree C G C.T.ids.reverse (startState C G) ([],[]) 0) := by
  intro f hf
  have hn : C.T.ids.reverse.Nodup := by simpa using C.T.nodup
  have he : C.T.ids.reverse.toFinset = univ := by ext; simp [C.T.all]
  have hr : ∀ p, startState C G = some p → G.routed path C.T.ids.reverse p.1 := by
    intro p hp
    cases hp
    exact route
  have hfree : free C G path C.T.ids.reverse (startState C G) := by
    intro p hp
    cases hp
    simp [clear,RecordState.empty]
  refine ⟨follow C G path f C.T.ids.reverse (startState C G) 0,
    replay C G path f (fun i c hi => allow i c (hf i c hi)) _ hn _ (fun _ _ => mem_univ _) _ _ _
      hr (comp.imp (fun {i j} h c he => h c (hf i c he))) hfree,?_,?_⟩
  · intro bits
    have hu : I.value (assigned f) ≤ C.U := by
      have hp (i : ι) (hi : i ∈ assigned f) : I.profit i ≤ C.P := by
        obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
        have h := (allow i c (hf i c hc)).1
        simp [Fixed.Config.allowed] at h
        exact h.2.1
      refine (sum_le_sum hp).trans ?_
      rw [sum_const,nsmul_eq_mul,U,ids_length]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) C.price
    apply le_trans _ (follow_lower C G path f _ _ _ _)
    linarith
  · intro bits hc
    have hb := follow_success C G path f bits hc C.T.ids.reverse [] (by simp) hn 0 G.start
      ⟨fun _ => RecordState.empty,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩ rfl
    rw [he,zero_sub] at hb
    rw [Instance.value,assigned,sum_filter]
    exact hb.symm.le

end SAP.Cells.Graph
