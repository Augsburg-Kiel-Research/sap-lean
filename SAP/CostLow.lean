/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostUnknown
public import SAP.QuantitativeTimeTileTable
public import SAP.QuantitativeTimeTrimMenu

@[expose] public section

/-! Composition for the branch in which tall tasks have low total profit. -/
namespace SAP.Runtime
open Quantitative Quantitative.Cutoff
open scoped Low

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

theorem HasInput.lowOutputs (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Quantitative.Cutoff.lowOutputs (D x).X k
      (D x).ids (D x).nodup (D x).all) := by
  have hs := Low.trimMenu h (Low.small h k)
  have ht := hs.solve h (HasSet.card (Low.ends h))
  apply Scan.append
  · exact Scan.cons (Low.unknown h k) ht
  exact h.firstOutputs k

end SAP.Runtime
