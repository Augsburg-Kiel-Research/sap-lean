/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeProducts

@[expose] public section

/-! Obtaining the minimum and maximum of each nonempty rational set. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

attribute [local instance 2100] Finset.decidableDforallFinset
variable {v : Ω → Finset ℚ}

theorem Rationals.minimum (h : Rationals e v) (hn : ∀ x, (v x).Nonempty) :
    Runs e (fun x => (v x).min' (hn x)) := by
  let c := setRead v e (fun _ => Function.Embedding.refl ℚ)
  have hl : Runs c (fun u => u.item) := HasSet.item
  have ht : Rationals c (fun u => v u.w) := h.capture
  have hj : Runs (setRead (fun u : Cursor (fun x => ordered (Function.Embedding.refl ℚ) (v x)) =>
      v u.w) c (fun _ => Function.Embedding.refl ℚ)) (fun u => u.item) := HasSet.item
  have he := HasSet.filter h (fun x i => ∀ j ∈ v x, i ≤ j)
    (HasSet.forallMem ht _ (hl.capture.le hj))
  apply HasSet.only he (i := fun x => (v x).min' (hn x))
  · exact fun x => mem_filter.mpr ⟨min'_mem _ _,fun _ hj => min'_le _ _ hj⟩
  · intro x i hi
    obtain ⟨hm,hk⟩ := mem_filter.mp hi
    exact le_antisymm (hk _ (min'_mem _ _)) (min'_le _ _ hm)


theorem Rationals.maximum (h : Rationals e v) (hn : ∀ x, (v x).Nonempty) :
    Runs e (fun x => (v x).max' (hn x)) := by
  let c := setRead v e (fun _ => Function.Embedding.refl ℚ)
  have hl : Runs c (fun u => u.item) := HasSet.item
  have ht : Rationals c (fun u => v u.w) := h.capture
  have hj : Runs (setRead (fun u : Cursor (fun x => ordered (Function.Embedding.refl ℚ) (v x)) =>
      v u.w) c (fun _ => Function.Embedding.refl ℚ)) (fun u => u.item) := HasSet.item
  have he := HasSet.filter h (fun x i => ∀ j ∈ v x, j ≤ i)
    (HasSet.forallMem ht _ (hj.le hl.capture))
  apply HasSet.only he (i := fun x => (v x).max' (hn x))
  · exact fun x => mem_filter.mpr ⟨max'_mem _ _,fun _ hj => le_max' _ _ hj⟩
  · intro x i hi
    obtain ⟨hm,hk⟩ := mem_filter.mp hi
    exact le_antisymm (le_max' _ _ hm) (hk _ (max'_mem _ _))

end Low

end SAP.Runtime
