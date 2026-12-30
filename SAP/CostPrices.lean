/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostGrids

@[expose] public section

namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

open Quantitative Quantitative.Price Cells
variable {D : Ω → Source} {m : Ω → ℕ}
    (T : ∀ x, Schedule (D x).X (m x))

theorem HasInput.priceIndices (h : HasInput e D) (hl : HasJobs e D (fun x => (T x).ids))
    (V : Plan) {q : Ω → ℚ} (hq : Runs e q) {r : Ω → ℕ} (hr : Runs e r) :
    Runs e (fun x => Layer.indices (T x) V (q x) (r x)) := by
  have he : Runs e (fun x => (Layer.extent (T x) V : ℤ)) :=
    ((Runs.const V.L).times (h.periods T hl)).intCast
  apply he.minusZ.enumZ he
  exact ((Runs.slot.phase V).equal hr.capture).conj
    (((Runs.const (4*K)).mul (Runs.slot.priceScale V)).le hq.capture)

end SAP.Runtime
