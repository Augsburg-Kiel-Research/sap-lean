/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneLists
public import SAP.QuantitativeSlabWide

@[expose] public section

/-! # Band boundaries and exact profit densities -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℤ}
    {r : Ω → ℚ} {D : Ω → Source} {i : ∀ x, (D x).Label}

theorem Runs.low (hn : Runs e n) : Runs e (fun x => Trim.Matrix.low (n x)) :=
  hn.pow2.div (.const 2)

theorem Runs.high (hr : Runs e r) (hn : Runs e n) :
    Runs e (fun x => Trim.Matrix.high (r x) (n x)) :=
  (hn.addZ (.const 1)).pow2.min hr

theorem HasJob.price (h : HasJob e D i) :
    Runs e (fun x => Trim.price (D x).X (i x)) :=
  h.profit.div h.height

end SAP.Runtime
