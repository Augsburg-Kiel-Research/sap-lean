/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsFixedReplay

@[expose] public section

/-!
# Reading a feasible output from the fixed-path table

Each accepted label is listed once. Reading these pairs gives both the
profit and the scaled load used in the terminal test.
-/

namespace SAP.Cells.Fixed.Config
open Game Planner Trace Finset

variable {ι : Type} {I : Instance ι} {m k : ℕ} (C : Config I m k)
    [Fintype ι] [DecidableEq ι]

def earned (I : Instance ι) (h : History ι k) := (h.map fun p => I.profit p.1).sum

theorem option_selected (r : Row C.State) (M : Fin k × ι → ℚ)
    (a : C.A) (bs : List C.A) :
    ∃ b ∈ a :: bs, execute C.η (C.U/(Scale.padded C.η C.N)^4) r M (options a bs) =
      execute C.η (C.U/(Scale.padded C.η C.N)^4) r M (.one b) := by
  induction bs with
  | nil => exact ⟨a,List.mem_cons_self,rfl⟩
  | cons c cs ih =>
    rw [options,execute]
    split
    · exact ⟨c,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
    · obtain ⟨b,hb,hb'⟩ := ih
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨b,List.mem_cons_self,hb'⟩
      · exact ⟨b,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb),hb'⟩

theorem payment (r : Row C.State) (M : Fin k × ι → ℚ) (i : ι) (s : C.State)
    (h : History ι k) :
    let a := execute C.η (C.U/(Scale.padded C.η C.N)^4) r M (C.stage i s)
    earned I (a.update h) = a.reward + earned I h := by
  cases s with
  | none => simp [stage,fixed,execute]
  | some q =>
    dsimp only [stage]
    obtain ⟨b,hb,he⟩ := C.option_selected r M (fixed 0 (some q) id) (C.choices q.val i)
    rw [he]
    rcases List.mem_cons.mp hb with rfl|hb
    · simp [fixed,execute]
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      simp [execute,accept,earned]

theorem paid (xs : List ι) (r : List (Row C.State)) (M : Fin k × ι → ℚ)
    (s : C.State) (h : History ι k) (v : ℚ) (hv : v = earned I h) :
    let answer := forward C.η (C.U/(Scale.padded C.η C.N)^4) C.terminal (C.stages xs) r s h v M
    answer.2 ≤ earned I answer.1 := by
  induction xs generalizing r M s h v with
  | nil =>
    have hu := mul_nonneg (Nat.cast_nonneg (α := ℚ) C.T.ids.length) C.price
    cases s <;> simp [stages,forward,terminal,hv,U,hu]
  | cons i xs ih =>
    simp only [stages,List.map_cons,forward]
    apply ih
    rw [C.payment,hv,add_comm]

def witness : History ι k :=
  if C.ok C.executePath.1 then C.executePath.1 else []

theorem witness_ok : C.ok C.witness := by
  unfold witness
  split
  · assumption
  · refine ⟨by simp [legal],fun _ => ?_⟩
    rw [lives]
    exact mul_nonneg (by linarith [C.upper]) (Nat.cast_nonneg _)

theorem witness_value : returned C.ok 0 C.executePath ≤ earned I C.witness := by
  have hp : C.executePath.2 ≤ earned I C.executePath.1 :=
    C.paid _ _ _ _ _ _ (by simp [earned])
  unfold returned witness
  split
  · exact max_le (List.sum_nonneg fun x hx => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      exact I.profit_nonneg _) hp
  · simp [earned]

def assigns (h : History ι k) (i : ι) := h.lookup i

omit [Fintype ι] in
theorem pair_iff {h : History ι k} (hn : (h.map Prod.fst).Nodup) {i : ι} {c : Fin k} :
    assigns h i = some c ↔ (i,c) ∈ h := by
  unfold assigns
  induction h with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨j,d⟩ := p
    rw [List.map_cons,List.nodup_cons] at hn
    by_cases hj : i = j
    · subst j
      have hno : (i,c) ∉ xs := fun h => hn.1 (List.mem_map.mpr ⟨_,h,rfl⟩)
      simp [hno,eq_comm]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr hj,hj,ih hn.2]

theorem selected_eq {h : History ι k} (hn : (h.map Prod.fst).Nodup) :
    assigned (assigns h) = (h.map Prod.fst).toFinset := by
  ext i
  simp only [assigned_iff,pair_iff hn,List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨c,hc⟩ => ⟨_,hc,rfl⟩,by rintro ⟨⟨j,c⟩,hj,rfl⟩; exact ⟨c,hj⟩⟩

theorem profit_eq {h : History ι k} (hn : (h.map Prod.fst).Nodup) :
    I.value (assigned (assigns h)) = earned I h := by
  rw [Instance.value,selected_eq hn,List.sum_toFinset _ hn,List.map_map]
  rfl

theorem lives_sum (h : History ι k) (j : Fin k × ι) :
    C.lives h j = (h.map fun p =>
      if j ∈ active (I := I) p.1 p.2 then C.z p.1 p.2 else 0).sum := by
  induction h with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,c⟩ := p
    simp only [lives,List.map_cons,List.sum_cons,ih]
    split <;> simp [add_comm]

theorem true_test {h : History ι k} (hn : (h.map Prod.fst).Nodup) (j : Fin k × ι) :
    ∑ i ∈ tests I (assigns h) j, C.means (assigns h) i = C.lives h j := by
  let g (i : ι) := if assigns h i = some j.1 ∧ I.Active i (I.start j.2)
    then C.means (assigns h) i else 0
  have he : ∑ i ∈ tests I (assigns h) j, C.means (assigns h) i =
      ∑ i ∈ assigned (assigns h), g i := by
    rw [tests,requests,sum_filter,assigned,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    cases assigns h i <;> simp
  rw [he,selected_eq hn,List.sum_toFinset _ hn,List.map_map,C.lives_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,c⟩ hi
  have ha := (pair_iff hn).mpr hi
  simp only [Function.comp_apply,g,active,mem_filter,mem_univ,true_and]
  rw [C.means_eq _ ha,ha]
  simp [eq_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem n_pos : 0 < (C.n:ℚ) := by
  have hd : 0 < (C.d:ℚ) := by
    exact_mod_cast (show 0 < C.d from Nat.succ_pos _)
  have he := Scale.pays_depth C.accuracy (by linarith [C.upper] : C.η ≤ 1) C.N
  exact pos_of_mul_pos_right (hd.trans_le he) C.accuracy.le

theorem allowed_pair {i : ι} {c : Fin k} (h : assigns C.witness i = some c) :
    C.permit i c = true ∧ I.profit i ≤ C.P ∧ I.height i ≤ delta C.η * C.width c := by
  have hw := C.witness_ok.1.2 (i,c) ((pair_iff C.witness_ok.1.1).mp h)
  simpa [allowed] using hw

def answer := assigned (assigns C.witness)

theorem fit (lo : Fin k → ℚ) (tag : ι ↪ ℕ)
    (hlo : ∀ c, 0 ≤ lo c) (htop : ∀ c, lo c + C.width c ≤ I.capacity)
    (hsep : ∀ c d, c ≠ d → lo c + C.width c ≤ lo d ∨ lo d + C.width d ≤ lo c) :
    ∃ y : ι → ℚ, I.Fits C.answer (fun i => (y i : ℝ)) ∧
      (∀ i c, assigns C.witness i = some c →
        C.permit i c = true ∧ lo c ≤ y i ∧ y i + I.height i ≤ lo c + C.width c) ∧
      (let groups := members (assigns C.witness)
       fillAll (C.η,(List.finRange k).map (fun c =>
        ((lo c,C.width c),(groups c).map (DSA.Machine.Boxing.item I.toInstance tag)))) =
        (List.finRange k).map (fun c => (groups c).map (fun i => (tag i,y i)))) := by
  have hm (j : Fin k × ι) : ∑ i ∈ tests I (assigns C.witness) j, C.means (assigns C.witness) i ≤
      (1-2*C.η)*C.n := (C.true_test C.witness_ok.1.1 j).le.trans (C.witness_ok.2 j)
  obtain ⟨y,hy,hc,he,_⟩ := realize tag (List.finRange k) List.mem_finRange
    C.accuracy C.upper C.n_pos C.positive hlo htop hsep
    (fun _ _ hi => (C.allowed_pair hi).2.2) hm
  exact ⟨y,hy,fun i c hi => ⟨(C.allowed_pair hi).1,hc i c hi⟩,he⟩

theorem comparison {x : ι → Fin k → ℚ} (A : Fractional I C.width C.η x)
    (allow : ∀ i c, 0 < x i c → C.permit i c = true)
    (limit : ∀ i c, 0 < x i c → I.profit i ≤ C.P)
    (hp : C.P ≤ fractionalValue I x)
    (hi : Fintype.card ι ≤ C.N) (hk : k ≤ C.N) :
    (1-11*C.η)*fractionalValue I x ≤ I.value C.answer := by
  rw [answer,profit_eq C.witness_ok.1.1]
  apply le_trans _ C.witness_value
  refine C.fixed_value A ?_ hp hi hk
  intro i c hx
  simp [allowed,allow i c hx,limit i c hx,A.small i c hx]

end SAP.Cells.Fixed.Config
