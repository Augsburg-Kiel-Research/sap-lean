/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Frame
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! No change in the error parameter is necessary to apply a positive-area
grid dissection to closed rational segments of arbitrary weights. -/
namespace SAP.Contact.Drawing.KB
open Finset Lax610153.Regions Lax610153.Definitions Lax610153.Dissection
open Lax263307.WeightedIndependentSet
noncomputable section
open scoped Classical

theorem ranked {δ : ℚ} {W : ℕ} (g : Regular) (cut : GridDissectionBound δ W) :
    Dissections ((W+2)^4) ((W+2)^8) (W+1) δ := by
  intro α inst F win w hw dis A
  let E := F.biUnion fun i => (win i).ends
  let e := (Fintype.equivFin F).symm
  let φ : Fin (Fintype.card F) → α := fun i => (e i).val
  have inj : Function.Injective φ := fun _ _ h => e.injective (Subtype.ext h)
  have mem (i) : φ i ∈ F := (e i).property
  have eq : univ.image φ = F := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem i
    · intro h
      obtain ⟨i,hi⟩ := e.surjective ⟨x,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  let a := fun i => win (φ i)
  have all (i) : (a i).ends ⊆ E := fun _ h => mem_biUnion.mpr ⟨_,mem i,h⟩
  have ind := independent E a all (fun i j x y h k =>
    inj (dis _ (mem i) _ (mem j) x y h k))
  obtain ⟨T,_,enough,t⟩ := cut (fun i => expand E (a i)) (fun _ => positive E _)
    (w ∘ φ) (fun i => hw _ (mem i)) (boxSet (outer E)) (enclosing E a) univ ind
  have sub : T.image φ ⊆ F := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem i
  refine ⟨axis E,boxSet (outer E),T.image φ,sub,?_,fun u _ =>
    (inside_expanded E u).trans (surrounds E u),?_⟩
  · have image_sum (U : Finset (Fin (Fintype.card F))) :
        weight (w ∘ φ) U = (U.image φ).sum w := by
      rw [sum_image inj.injOn]
      rfl
    rw [image_sum,image_sum,eq] at enough
    linarith only [enough,sum_sdiff sub (f := w)]
  · let R := fun i => ((axis E).cell (win i)).box
    apply carved (R := R) (φ := φ) g (fun i => inside_expanded E (a i)) _ t _ (bigger E)
    · intro i hi
      let c := (axis E).cell (win i)
      exact ⟨(c.l,c.d),⟨le_rfl,c.lr⟩,le_rfl,c.du⟩
    · intro i hi _ _ _
      exact mem_image.mp hi

end
end SAP.Contact.Drawing.KB
