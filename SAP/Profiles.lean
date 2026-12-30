/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Sweep

@[expose] public section

/-! If at most q of the processed tasks on the frontier are selected,
we only pay for their labels and choices, even if all input tasks meet. -/
namespace SAP.Sweep
open DSA.Sweep
variable {ι : Type} [DecidableEq ι]

/-- Enumerate up to q writes to an initially empty assignment. -/
def profiles (ids : List ι) (cap : ℕ) : ℕ → List (ι → ℕ)
  | 0 => [fun _ => 0]
  | q+1 => (profiles ids cap q).flatMap fun x =>
    x :: ids.flatMap fun i => (List.range (cap+1)).map (put x i)

theorem profiles_length (ids : List ι) (cap q : ℕ) :
    (profiles ids cap q).length = (1 + ids.length * (cap+1))^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [profiles,List.length_flatMap,List.length_cons,List.length_map,List.length_range,
      List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]
    rw [add_comm (ids.length * (cap+1)) 1]

theorem represent {ids : List ι} {cap q : ℕ} (x : ι → ℕ) (xs : List ι)
    (hs : xs ⊆ ids) (hb : ∀ i ∈ xs, x i ≤ cap) (hq : xs.length ≤ q) :
    ∃ y ∈ profiles ids cap q, ∀ i, y i = if i ∈ xs then x i else 0 := by
  induction q generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨_,List.mem_singleton_self _,by simp [this]⟩
  | succ q ih =>
    cases xs with
    | nil =>
      obtain ⟨y,hy,he⟩ := ih [] hs hb (by simp)
      exact ⟨y,List.mem_flatMap.mpr ⟨y,hy,List.mem_cons_self⟩,he⟩
    | cons i xs =>
      obtain ⟨y,hy,he⟩ := ih xs (fun j hj => hs (List.mem_cons_of_mem _ hj))
        (fun j hj => hb j (List.mem_cons_of_mem _ hj)) (Nat.le_of_succ_le_succ hq)
      refine ⟨put y i (x i),List.mem_flatMap.mpr ⟨y,hy,List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨i,hs List.mem_cons_self,List.mem_map.mpr
          ⟨x i,List.mem_range.mpr (Nat.lt_succ_iff.mpr (hb _ List.mem_cons_self)),rfl⟩⟩)⟩,?_⟩
      intro j
      by_cases hj : j = i
      · simp [put,hj]
      · simp [put,hj,he]

variable {meet : ι → ι → Prop} [DecidableRel meet]
  {check : List ι → (ι → ℕ) → Bool} {cap q : ℕ}
  {seen future ids : List ι} {pay : ι → ℕ → ℚ}

theorem sparse (laws : LocalTest meet check cap) (hs : seen ⊆ ids)
    (hq : ∀ x, check seen x = true →
      ((frontier meet seen future).filter (fun i => x i != 0)).length ≤ q) :
    (dp pay meet check cap seen future).length ≤ (1 + ids.length * (cap+1))^q := by
  let k := key meet seen future
  rw [← profiles_length,← List.length_map (f := k),← List.length_map (f := k)
    (as := profiles ids cap q)]
  apply (distinct pay meet check cap seen future).length_le_of_subset
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  have hc := sound laws hx
  have ht : ((frontier meet seen future).filter (fun i => x i != 0)) ⊆ seen :=
    fun i hi => (mem_frontier.mp (List.mem_filter.mp hi).1).1
  obtain ⟨y,hy,he⟩ := represent x _ (ht.trans hs)
    (fun i hi => laws.bounded hc (ht hi)) (hq x hc)
  refine List.mem_map.mpr ⟨y,hy,List.map_congr_left ?_⟩
  intro i hi
  by_cases hz : x i = 0 <;> simp [he,hi,hz]

end SAP.Sweep
