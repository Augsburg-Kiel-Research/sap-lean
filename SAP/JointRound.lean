/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointContact
public import SAP.ContactBands

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Contact Explicit
variable {X : Instance ι} {s : Finset ι} {y : ι → ℝ} {A H : List ℚ} {d : ℕ}

theorem extend {z : ℚ} {k l : ℕ} (h : k ≤ l) (hz : z ∈ grid A H k) :
    z ∈ grid A H l := by
  induction h with
  | refl => exact hz
  | step _ ih => exact mem_step.mpr (Or.inl ih)

theorem round (hy : X.Fits s y) (ha : 0 ∈ A)
    (hk : Short (link X s y A) d) (ids : List ι) (all : ∀ i, i ∈ ids) :
    ∃ z : ι → ℚ, X.Fits s (fun i => (z i : ℝ)) ∧
      (∀ i ∈ s, z i ∈ grid A (ids.map X.height) d ∧ (z i:ℝ) ≤ y i ∧
        ∀ b ∈ A, (b:ℝ) ≤ y i → b ≤ z i) ∧
      ∀ i ∈ s, ∀ j ∈ s, X.Meet i j → y i+X.height i ≤ y j → z i+X.height i ≤ z j := by
  let H := ids.map X.height
  have height (i) (hi : i ∈ s) : X.height i ∈ H :=
    List.mem_map.mpr ⟨i,all i,rfl⟩
  obtain ⟨r,hr,incr⟩ := ranking _ hk
  let L (i) := grid A H (r i)
  have zero (i) : 0 ∈ L i := mem_base ha _ _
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
    by_cases close : ¬∃ b ∈ A, y i+X.height i ≤ b ∧ (b:ℝ) ≤ y j
    · have h : r i + 1 ≤ r j := incr _ _ ⟨hi,hj,hm,close,e⟩
      have step' : z i+X.height i ∈ grid A H (r i+1) :=
        mem_step.mpr (Or.inr ⟨_,(hz i hi).1,_,height i hi,rfl⟩)
      exact (hz j hj).2.2 _ (extend h step') (le.trans e)
    · obtain ⟨b,hb,hb',hle⟩ := of_not_not close
      exact le_trans (Rat.cast_le.mp (le.trans hb')) ((hz j hj).2.2 _ (mem_base hb H _) hle)
  refine ⟨z,⟨?_,?_,?_⟩,fun i hi => ⟨extend (hr i) (hz i hi).1,
    (hz i hi).2.1,?_⟩,respects⟩
  · intro i hi
    exact Rat.cast_nonneg.mpr ((hz i hi).2.2 _ (zero i) (by simpa using hy.bottom i hi))
  · intro i hi
    exact (add_le_add_left (hz i hi).2.1 _).trans (hy.top i hi)
  · intro i hi j hj ne hm
    rcases hy.sep i hi j hj ne hm with e|e
    · left; exact_mod_cast respects i hi j hj hm e
    · right; exact_mod_cast respects j hj i hi (X.meet_symm hm) e

  · exact fun b hb => (hz i hi).2.2 b (mem_base hb H _)

end SAP.Joint
