/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactRank

@[expose] public section

/-! Round independently at each vertex using the depth of its incoming
contact paths. Near predecessors fit by increasing the grid depth. Far
predecessors are separated by an anchor. -/
namespace SAP.Contact
open Explicit Finset
variable {ι : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ} {τ : ℚ} {K : ℕ}

theorem round_guard (t : ℕ) (hy : X.Fits s y) (ht : 0 < τ)
    (hu : ∀ i ∈ s, (τ:ℝ)*(y i+X.height i) ≤ X.height i)
    (hk : Short (edge X s y τ) K) (ids : List ι) (all : ∀ i ∈ s, i ∈ ids) :
    ∃ z : ι → ℚ, X.Fits s (fun i => (z i : ℝ)) ∧
      (∀ i ∈ s, z i ∈ positions τ (ids.map X.height) (K+t) ∧ (z i:ℝ) ≤ y i ∧
        (0 < t → (X.height i:ℝ) ≤ y i → X.height i ≤ z i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, X.Meet i j → y i+X.height i ≤ y j → z i+X.height i ≤ z j := by
  let H := ids.map X.height
  have height (i) (hi : i ∈ s) : X.height i ∈ H :=
    List.mem_map.mpr ⟨i,all i hi,rfl⟩
  obtain ⟨r,hr,incr⟩ := ranking _ hk
  let L (i) := positions τ H (r i + t)
  have zero (i) : 0 ∈ L i := mem_base (List.mem_cons_self (a := 0)) _ _
  have choose (i : ι) : ∃ v : ℚ, i ∈ s → v ∈ L i ∧ (v:ℝ) ≤ y i ∧
      ∀ b ∈ L i, (b:ℝ) ≤ y i → b ≤ v := by
    obtain ⟨z,hz⟩ := down _ (zero i) y
    exact ⟨z i,fun hi => hz i (hy.bottom i hi)⟩
  obtain ⟨z,hz⟩ := Classical.skolem.mp choose
  have respects (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hm : X.Meet i j)
      (e : y i+X.height i ≤ y j) : z i+X.height i ≤ z j := by
    have le : ((z i + X.height i:ℚ):ℝ) ≤ y i+X.height i := by
      rw [Rat.cast_add]
      exact add_le_add_left (hz i hi).2.1 _
    by_cases close : (1-(τ:ℝ)/2)*y j ≤ y i+X.height i
    · have h : r i + 1 ≤ r j := incr _ _ ⟨hi,hj,hm,close,e⟩
      have step' : z i+X.height i ∈ positions τ H (r i+t+1) :=
        mem_step.mpr (Or.inr ⟨_,(hz i hi).1,_,height i hi,rfl⟩)
      exact (hz j hj).2.2 _ (monotone (show r i + t + 1 ≤ r j + t by omega) step') (le.trans e)
    · obtain ⟨b,hb,hb',hle⟩ := bridge ht (X.pos i) (height i hi) (hy.bottom i hi)
        (hu i hi) (lt_of_not_ge close) e
      exact le_trans (Rat.cast_le.mp (le.trans hb')) ((hz j hj).2.2 _ (mem_base hb H _) hle)
  refine ⟨z,⟨?_,?_,?_⟩,fun i hi => ⟨monotone (Nat.add_le_add_right (hr i) t) (hz i hi).1,
    (hz i hi).2.1,?_⟩,respects⟩
  · intro i hi
    exact Rat.cast_nonneg.mpr ((hz i hi).2.2 _ (zero i) (by simpa using hy.bottom i hi))
  · intro i hi
    exact (add_le_add_left (hz i hi).2.1 _).trans (hy.top i hi)
  · intro i hi j hj ne hm
    rcases hy.sep i hi j hj ne hm with e|e
    · left; exact_mod_cast respects i hi j hj hm e
    · right; exact_mod_cast respects j hj i hi (X.meet_symm hm) e

  · intro ht' hy'
    have hm : X.height i ∈ positions τ H (0+1) :=
      mem_step.mpr (Or.inr ⟨0,mem_base List.mem_cons_self _ _,_,height i hi,zero_add _⟩)
    exact (hz i hi).2.2 _ (monotone (show 0+1 ≤ r i+t by omega) hm) hy'

theorem round (hy : X.Fits s y) (ht : 0 < τ)
    (hu : ∀ i ∈ s, (τ:ℝ)*(y i+X.height i) ≤ X.height i)
    (hk : Short (edge X s y τ) K) (ids : List ι) (all : ∀ i ∈ s, i ∈ ids) :
    ∃ z : ι → ℚ, X.Fits s (fun i => (z i : ℝ)) ∧
      (∀ i ∈ s, z i ∈ positions τ (ids.map X.height) K ∧ (z i:ℝ) ≤ y i) ∧
      ∀ i ∈ s, ∀ j ∈ s, X.Meet i j → y i+X.height i ≤ y j → z i+X.height i ≤ z j := by
  obtain ⟨z,hz,hb,hs⟩ := round_guard 0 hy ht hu hk ids all
  exact ⟨z,hz,fun i hi => ⟨(hb i hi).1,(hb i hi).2.1⟩,hs⟩

/-- A third simultaneous body cannot intervene in a contact. -/
theorem consecutive {i j k : ι} (h : edge X s y τ i j)
    (ht : 0 < τ) (hu : τ ≤ 1) (hk : (τ:ℝ)*(y k+X.height k) ≤ X.height k)
    (low : y i+X.height i ≤ y k) (high : y k+X.height k ≤ y j) : False := by
  have t := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hj : 0 < y j := by
    by_contra! h'
    have hneg := mul_nonpos_of_nonneg_of_nonpos t.le h'
    linarith only [h.2.2.2.1,low,high,X.height_pos k,hneg]
  have hu' : (τ:ℝ) ≤ 1 := by exact_mod_cast hu
  linarith only [h.2.2.2.1,low,hk,mul_pos t hj,
    mul_le_mul_of_nonneg_left high (sub_nonneg.mpr hu')]

end SAP.Contact
