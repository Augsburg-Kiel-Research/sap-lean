/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMark

@[expose] public section

/-! Testing whether the preceding mark has ended and generating every newly announced mark. -/
namespace SAP.Runtime
open Cells


variable {S : Type}


variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MarkSheet S}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).J}
    {s t : ∀ x, Option (P x).J} {a : ∀ x, (P x).Arc}
    {c : ∀ x, Fin (P x).k}

theorem HasMarkArc.task (h : HasMarkArc e P a) :
    HasJob e (fun x => (P x).D) (fun x => (a x).task) := h.fst

theorem HasMarkArc.prev (h : HasMarkArc e P a) :
    HasPrev e P (fun x => (a x).prev) := h.snd.fst

theorem HasMarkArc.add (h : HasMarkArc e P a) :
    HasPrev e P (fun x => (a x).add) := h.snd.snd

theorem HasMarkArc.after (h : HasMarkArc e P a) :
    HasPrev e P (fun x => Marks.after (a x)) := HasMaybe.or h.add h.prev

theorem HasMarks.label (h : HasMarks e P) (hj : HasMark e P j) :
    HasJob e (fun x => (P x).D) (fun x => (P x).M.label (j x)) :=
  (h.info id (Runs.input _) hj).1

theorem HasMarks.first (h : HasMarks e P) (hj : HasMark e P j) :
    Runs e (fun x => (P x).M.first (j x)) := h.board.first.apply (h.label hj)

theorem HasMarks.last (h : HasMarks e P) (hj : HasMark e P j) :
    Runs e (fun x => (P x).M.last (j x)) := h.board.last.apply (h.label hj)

theorem HasMarks.vacant (h : HasMarks e P) (hs : HasPrev e P s)
    (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => decide ((P x).M.vacant (s x) (i x))) := by
  let r := read (fun x => (s x).toList) e (fun x => (P x).name)
  have hc : HasMarks r (fun u => P u.w) := h.capture
  have hj : HasMark r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply (Scan.all hs (fun x j => decide ((P x).M.last j < (P x).B.T.first (i x)))
    ((hc.last hj).ltN (h.board.first.apply hi).capture)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Marks.vacant]

theorem HasMarks.choices (h : HasMarks e P) (hi : HasJob e (fun x => (P x).D) i)
    (hs : HasPrev e P s) :
    Scan e (fun x => (P x).M.choices (i x) (s x)) (fun x => (P x).edge) := by
  let r := read (fun x => (P x).M.marks) e (fun x => (P x).name)
  have hc : HasMarks r (fun u => P u.w) := h.capture
  have hj : HasMark r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hus := (hc.info id (Runs.input _) hj).2.1
  have hall := h.vacant hs hi
  have hf := h.board.first.apply hi
  have hm := Scan.filter h.marks (fun x j => decide ((P x).M.vacant (s x) (i x) ∧
      (P x).M.usable j ∧ (P x).B.T.first (i x) ≤ (P x).M.first j))
    (hall.capture.conj (hus.test.conj (hf.capture.leN (hc.first hj))))
  unfold Marks.choices
  apply Runs.cons (hi.pair (hs.pair (.const [])))
  apply Scan.mapTo hm
  exact hi.capture.pair (hs.capture.pair (Runs.item _ _ _).single)

end SAP.Runtime
