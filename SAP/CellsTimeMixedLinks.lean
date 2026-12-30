/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedItem

@[expose] public section

/-! Computing both boundary states by filtering the two controller records. -/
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

theorem HasMixArc.before (h : HasMixArc e P b) (hp : HasMixed e P) (d : Bool) :
    HasMixPick e P (fun x => ((P x).C.left (P x).T (b x)).2 d) := by
  let c := read (fun x => ((b x).2 d).toList) e (fun x => (P x).item)
  have hc : HasMixed c (fun u => P u.w) := hp.capture
  have hj : HasMixItem c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply (Scan.filter (h.frame.pick (.const d)) (fun x j =>
    decide ((P x).T.first j.1 < (b x).1.val))
    ((hc.schedule.first.apply hj.job).ltN h.time.capture)).congr
  intro x
  simp [Controls.left,MixedCase.C,Menu.controls,Option.toList_filter]
  rfl

theorem HasMixArc.after (h : HasMixArc e P b) (hp : HasMixed e P) (d : Bool) :
    HasMixPick e P (fun x => ((P x).C.right (P x).T (b x)).2 d) := by
  let c := read (fun x => ((b x).2 d).toList) e (fun x => (P x).item)
  have hc : HasMixed c (fun u => P u.w) := hp.capture
  have hj : HasMixItem c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply (Scan.filter (h.frame.pick (.const d)) (fun x j =>
    decide ((b x).1.val < (P x).T.last j.1))
    (h.time.capture.ltN (hc.schedule.last.apply hj.job))).congr
  intro x
  simp [Controls.right,MixedCase.C,Menu.controls,Option.toList_filter]
  rfl

theorem HasMixArc.left (h : HasMixArc e P b) (hp : HasMixed e P) :
    HasMixKey e P (fun x => (P x).C.left (P x).T (b x)) :=
  h.time.pair ((h.before hp false).pair (h.before hp true))

theorem HasMixArc.right (h : HasMixArc e P b) (hp : HasMixed e P) :
    HasMixKey e P (fun x => (P x).C.right (P x).T (b x)) :=
  (h.time.plus (.const 1)).pair ((h.after hp false).pair (h.after hp true))

end SAP.Runtime
