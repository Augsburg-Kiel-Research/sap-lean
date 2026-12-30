/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeDirect

@[expose] public section

/-!
# Moving the medium tasks below exterior bodies

Stacking a near-edge pair never increases either original address.
A small task meeting the ceiling band must be above each medium
neighbor in the original comparison. The same applies at the other
edge by reflection.
-/
noncomputable section
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} (X : Instance ι) (y : ι → ℝ)

def mirror (i : ι) := (X.capacity:ℝ) - (y i + X.height i)

variable {X y} {s m : Finset ι} {u : ℝ} {i j : ι}

theorem mirror_fits (h : X.Fits s y) : X.Fits s (mirror X y) := by
  constructor
  · intro i hi
    exact sub_nonneg.mpr (h.top i hi)
  · intro i hi
    unfold mirror
    linarith only [h.bottom i hi]
  · intro i hi j hj ne hm
    unfold mirror
    rcases h.sep i hi j hj ne hm with he | he
    · right; linarith only [he]
    · left; linarith only [he]

theorem NearEdges.mirrored (h : NearEdges X m y u) : NearEdges X m (mirror X y) u := by
  refine ⟨mirror_fits h.fits,h.tall,?_⟩
  intro i hi he
  apply h.edge i hi
  unfold Interior mirror at he
  constructor <;> linarith only [he.1,he.2]

theorem NearEdges.stack_down (h : NearEdges X m y u) (hj : j ∈ m) :
    ((stack X (push X m y u)).addr j:ℝ) ≤ y j := by
  rcases stack_source X (push X m y u) j with hz | ⟨hne,k,hk,hm,hz,he⟩
  · rw [hz,Rat.cast_zero]; exact h.fits.bottom j hj
  · have ne : j ≠ k := fun he => hne (he.symm ▸ hz)
    rw [he]
    rcases h.fits.sep j hj k hk ne hm with hv | hv
    · have hl := (h.opposite hj hk hv).1
      exact False.elim (hne (ite_eq_left hl))
    · linarith only [hv,h.fits.bottom k hk]

def Above (X : Instance ι) (a : Answer ι) (s : Finset ι) (y : ι → ℝ) : Prop :=
  X.Fits s y ∧ Disjoint a.tasks s ∧
  ∀ i ∈ s, ∀ j ∈ a.tasks, X.Meet i j → (a.addr j:ℝ) + X.height j ≤ y i

theorem NearEdges.above [DecidableEq ι] (h : NearEdges X m y u) (hd : Disjoint m s)
    (hy : X.Fits (m ∪ s) y) (hu : ∀ i ∈ s, (X.capacity:ℝ)-u < y i+X.height i)
    :
    Above X (stack X (push X m y u)) s y := by
  refine ⟨hy.restrict subset_union_right,hd,?_⟩
  intro i hi j hj hm
  have ne : j ≠ i := fun e => disjoint_left.mp hd hj (e.symm ▸ hi)
  rcases hy.sep j (mem_union_left _ hj) i (mem_union_right _ hi) ne (X.meet_symm hm) with he | he
  · exact (add_le_add_left (h.stack_down hj) _).trans he
  · linarith only [he,hu i hi,h.tall j hj,h.fits.top j hj]

end SAP.Quantitative.Rows
