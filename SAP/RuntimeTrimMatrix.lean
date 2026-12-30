/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimRates
public import SAP.QuantitativeTimeBook

@[expose] public section

/-! # Endpoint tabulation and empty bands in the slab program -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}


abbrev pairRead (e : Ω → R) (P : Ω → Book S W) :=
  read (fun x => (P x).survey.states ×ˢ (P x).survey.states) e
    (fun x z => ((P x).key z.1,(P x).key z.2))

theorem HasBook.tabulate (h : HasBook e P)
    (f : ∀ x, Trim.Block (P x).D.Label (P x).σ (P x).W)
    (hf : HasPieces (pairRead e P) (fun u => P u.w) (fun u => f u.w u.item.1 u.item.2)) :
    HasMatrix e P (fun x => Trim.Matrix.tabulate (P x).survey (f x)) := by
  apply (h.states.product h.states).bind
  apply Scan.mapTo hf
  exact (Runs.input (pairRead e P)).snd.capture.pair (Runs.item _ _ _)

theorem HasBook.blank (h : HasBook e P) (hl : Runs e l) (hr : Runs e r)
    (ha : HasMark e P a) (hb : HasMark e P b) :
    HasPieces e P (fun x => ((P x).survey.options (l x) (r x) (a x) (b x)).map fun w =>
      ⟨w,⟨∅,fun _ => 0⟩⟩) := by
  apply Scan.mapTo (h.getOptions id (Runs.input _) hl hr ha hb)
  exact (Runs.item _ _ _).pair h.data.skip.capture

theorem HasBook.gap (h : HasBook e P) (hl : Runs e l) (hr : Runs e r) :
    HasMatrix e P (fun x => Trim.Matrix.gap (P x).survey (l x) (r x)) := by
  have t := Runs.input (pairRead e P)
  have hc := h.getOptions Cursor.w t.fst (a := fun u => u.item.1) (b := fun u => u.item.2)
    hl.capture hr.capture t.snd.fst t.snd.snd
  apply h.tabulate
  apply Scan.mapTo hc
  exact (Runs.item _ _ _).pair h.data.skip.capture.capture

end Low
end SAP.Runtime
