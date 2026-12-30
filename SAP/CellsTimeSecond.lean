/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositive
public import SAP.CellsTimeZero
public import SAP.CellsSecond

@[expose] public section

/-! Binary polynomial time for the complete second comparison with no assumption on height ratios. -/
namespace SAP.Runtime
open Cells


open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}

open Quantitative.Cutoff

theorem HasInput.radius (h : HasInput e D) (k : ℕ) :
    Runs e (fun x => Quantitative.Cutoff.radius (D x).X k) :=
  (Runs.const σ).mul (h.firstSide k)

theorem HasSchedule.run (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (ht : HasEntries e D H) (ok : ∀ x, 2*r x < (D x).X.capacity) :
    HasAnswer e D (fun x => Layer.run (T x) (r x) (ok x) (a x) (H x)) :=
  h.finish (h.positive hr ha ht ok)

theorem HasInput.secondOutputs (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Quantitative.Cutoff.secondOutputs
      (D x).X k (D x).ids (D x).nodup (D x).all) := by
  let c := read (fun _ => List.range n) e (fun _ i => i)
  have hc : HasInput c (fun u => D u.w) := h.capture
  unfold Quantitative.Cutoff.secondOutputs
  dsimp only
  apply Scan.mapTo (Runs.const (List.range n)).records
  exact hc.schedule.run (hc.radius k) Runs.slot (hc.schedule.seedEntries k)
    (fun u => radius_small (D u.w).X k)

theorem second_time (k : ℕ) :
    ∃ f : Input → List Output, Turing.MultiTapeTM.ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data =
        (Quantitative.Cutoff.secondOutputs D.X k D.ids D.nodup D.all).map D.answer :=
  HasInput.secondOutputs (Runs.input Source.data) k

end SAP.Runtime
