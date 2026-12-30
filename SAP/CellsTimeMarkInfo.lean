/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMarkEdges

@[expose] public section

/-! Each announcement earns the new mark's profit and replaces the preceding trailing-gap reward. -/
namespace SAP.Runtime
open Cells


variable {S : Type}


variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MarkSheet S}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).J}
    {s t : ∀ x, Option (P x).J} {a : ∀ x, (P x).Arc}
    {c : ∀ x, Fin (P x).k}

theorem HasMarks.credit (h : HasMarks e P) (hs : HasPrev e P s) (ht : HasPrev e P t) :
    Runs e (fun x => (P x).M.gap (s x) (t x)) :=
  h.gap id (Runs.input _) hs ht

theorem HasMarks.pay (h : HasMarks e P) (ha : HasMarkArc e P a) :
    Runs e (fun x => (P x).M.pay (a x)) := by
  let r := read (fun x => (a x).add.toList) e (fun x => (P x).name)
  have hc : HasMarks r (fun u => P u.w) := h.capture
  have hj : HasMark r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasPrev r (fun u => P u.w) (fun u => (a u.w).prev) := ha.prev.capture
  have ht : HasPrev r (fun u => P u.w) (fun u => some u.item) := hj.single
  have hz : HasPrev r (fun u => P u.w) (fun _ => none) := Runs.const []
  have hg := (hc.info id (Runs.input _) hj).2.2.2
  have fee := (((hc.credit hs ht).add hg).add (hc.credit ht hz)).sub (hc.credit hs hz)
  apply (HasMaybe.elim ha.add (.const 0) (fun x j => (P x).M.gap (a x).prev (some j) +
    (P x).M.gain j + (P x).M.gap (some j) none - (P x).M.gap (a x).prev none) fee).congr
  intro x
  unfold Marks.pay
  cases (a x).add <;> rfl

theorem HasMarks.openCell (h : HasMarks e P) (hj : HasMark e P j)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (P x).M.openAt (j x) (c x)) :=
  HasColumns.apply (h.info id (Runs.input _) hj).2.2.1 (i := c) hc

theorem HasMarks.limit (h : HasMarks e P) (ha : HasMarkArc e P a)
    (hv : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (P x).M.limit (a x) (c x)) := by
  let r := read (fun x => (a x).add.toList) e (fun x => (P x).name)
  have hc : HasMarks r (fun u => P u.w) := h.capture
  have hj : HasMark r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ho := hc.openCell (c := fun u : Cursor (fun x => (a x).add.toList) => c u.w) hj hv.capture
  apply (HasMaybe.elim ha.add h.board.times (fun x j =>
    if (P x).M.openAt j (c x) then (P x).m else (P x).M.first j)
    (ho.test.branch hc.board.times (hc.first hj))).congr
  intro x
  unfold Marks.limit
  cases (a x).add <;> rfl

theorem HasMarks.allow (h : HasMarks e P) (ha : HasMarkArc e P a)
    (hv : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (P x).M.allow (a x) (c x)) := by
  let r := read (fun x => (Marks.after (a x)).toList) e (fun x => (P x).name)
  have hc : HasMarks r (fun u => P u.w) := h.capture
  have hj : HasMark r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht : HasJob r (fun u => (P u.w).D) (fun u => (a u.w).task) := ha.task.capture
  have ho := hc.openCell (c := fun u : Cursor (fun x => (Marks.after (a x)).toList) => c u.w) hj hv.capture
  have hu := hc.permit id (Runs.input _) ht
  have hh := ht.meet (hc.label hj)
  apply (HasMaybe.elim ha.after (.const false) (fun x j => decide ((P x).M.permit (a x).task ∧
    (P x).D.X.Meet (a x).task ((P x).M.label j) ∧ (P x).M.openAt j (c x)))
    (hu.test.conj (hh.conj ho.test))).congr
  intro x
  unfold Marks.allow
  cases Marks.after (a x) with
  | none => rfl
  | some => simp [Marks.hits_iff]

end SAP.Runtime
