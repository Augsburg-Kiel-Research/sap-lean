/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Approximation
public import SAP.CostAlgorithm
public import SAP.Guarantee

@[expose] public section

/-! # The polynomial-time approximation theorem

The machine reads a capacity and task records in binary. Both the order
and the finite identifiers in the mathematical solver come from the
positions of these records. The fixed width is independent of the input. -/
namespace SAP
open SAP.Runtime Quantitative.Cutoff Turing.MultiTapeTM
open scoped SAP.Runtime.Low

attribute [local irreducible] Quantitative.Cutoff.algorithm cutWidth
set_option synthInstance.maxSize 2048

theorem solve_time :
    ∃ f : Input → Output, ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data = D.answer (solve D.X D.ids D.nodup D.all D.tag) := by
  unfold solve
  exact HasInput.algorithm (D := id) (e := Source.data) (Runs.input Source.data) cutWidth

attribute [local irreducible] solve

private theorem target_cast (n : ℕ) :
    ((3/2 - 1/2^n : ℚ) : ℝ) = (3/2 - 1/2^n : ℝ) := by
  push_cast
  rfl

private def achieves (D : Source) (r : ℚ) (a : Answer D.Label) : Prop :=
  D.X.Approx r a.tasks a.addr

private theorem correct (D : Source) :
    achieves D (3/2 - 1/2^128) (solve D.X D.ids D.nodup D.all D.tag) :=
  solve_approx D.X D.ids D.nodup D.all D.tag

private theorem implement {r : ℚ} (a : ∀ D : Source, Answer D.Label)
    (ht : Runs Source.data (fun D => D.answer (a D)))
    (ha : ∀ D, achieves D r (a D)) : PolynomialApprox (r : ℝ) :=
  PolynomialApprox.of_machine a ht ha

private theorem approximation_cast : PolynomialApprox ((3/2 - 1/2^128 : ℚ) : ℝ) :=
  implement (r := 3/2 - 1/2^128)
    (fun D : Source => solve D.X D.ids D.nodup D.all D.tag)
    solve_time correct

/-- A single deterministic polynomial-time machine achieves the strict
factor at the input capacity against all real-address packings. -/
theorem approximation : PolynomialApprox (3/2 - 1/2^128) :=
  Eq.mp (congrArg PolynomialApprox (target_cast 128)) approximation_cast

end SAP
