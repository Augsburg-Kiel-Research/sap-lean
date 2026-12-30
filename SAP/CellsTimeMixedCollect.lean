/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedData

@[expose] public section

/-! Restoring the higher-rank table entries selected by the local optimizer. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}

theorem HasMixRows.get {j : ∀ x, Fin (rs x).length} (h : HasMixRows e P rs)
    (hj : Runs e (fun x => (j x).val)) :
    HasMixRow e P (fun x => (rs x).get (j x)) := by
  apply ((h.atIndex hj).getD (.const default)).congr
  intro x
  simp

theorem HasMixed.collect (h : HasMixed e P) (hr : HasMixRows e P rs)
    {js : ∀ x, List (Fin (rs x).length)} (hj : HasDates e js) :
    HasAnswer e (fun x => (P x).D) (fun x => Levels.collect (rs x) (js x)) := by
  let c := read js e (fun _ i => i.val)
  have hc : HasMixRows c (fun y => P y.w) (fun y => rs y.w) := hr.capture
  have ha : HasAnswers e (fun x => (P x).D)
      (fun x => (js x).map fun j => ((rs x).get j).body) := by
    apply Scan.mapTo hj
    exact (hc.get (j := fun y : Cursor js => y.item) (Runs.item _ _ _)).snd.snd
  apply (ha.stack h.schedule.data h.schedule.data.skip).congr
  intro x
  apply congrArg (P x).D.answer
  dsimp only
  induction js x with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.foldr_cons,ih]
    rfl

end SAP.Runtime
