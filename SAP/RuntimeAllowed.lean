/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSlots

@[expose] public section

/-! # Edge restrictions and expiration times on a joint board -/
namespace SAP.Runtime
open Cells


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {P : Ω → Sheet}
    {i : ∀ x, (P x).D.Label} {v u : ∀ x, (P x).B.Vertex}
    {a : ∀ x, (P x).B.Arc} {n : Ω → ℕ}


variable {c : ∀ x, Fin (P x).k}

theorem HasSlots.openCell (h : HasSlots e P)
    (hi : HasJob e (fun x => (P x).D) i) (hn : Runs e n)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => decide ((P x).B.openCell (i x) (n x) (c x))) := by
  have b := h.gate.menu.addr hn
  have l := HasColumns.apply h.lo (i := c) hc
  have w := HasColumns.apply h.width (i := c) hc
  exact ((l.add w).le b).disj ((b.add hi.height).le l)

theorem HasSlots.limit (h : HasSlots e P) (ha : HasArc e P a)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (P x).B.limit (a x) (c x)) :=
  ((ha.code.equal (.const 0)).disj (h.openCell (c := c) ha.task ha.code hc)).branch
    h.times (h.first.apply ha.task)

attribute [local instance 2000] List.decidableBAll

private theorem mayUse_eq {ι : Type} [DecidableEq ι] {X : Instance ι} {m k : ℕ}
    (B : Board X m k) (v : B.Arc) (c : Fin k) :
    B.mayUse v c = (decide (v.code = 0) && (B.past v.task).all (fun j =>
      decide (v.src.val j ≠ 0 → X.Meet v.task j → B.openCell j (v.src.val j) c))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Board.mayUse,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true]

theorem HasSlots.clearTest (h : HasSlots e P) (ha : HasArc e P a)
    (hi : HasJob e (fun x => (P x).D) i) (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => decide ((a x).src.val (i x) ≠ 0 → (P x).D.X.Meet (a x).task (i x) →
      (P x).B.openCell (i x) ((a x).src.val (i x)) (c x))) := by
  have n : Runs e (fun x => (a x).src.val (i x)) := ha.src.val.apply hi
  have test := (n.equal (.const 0)).or
    ((ha.task.meet hi).negBool.or (h.openCell (c := c) hi n hc))
  apply test.congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  simp only [Ne,imp_iff_not_or,not_not]

theorem HasSlots.mayUse (h : HasSlots e P) (ha : HasArc e P a)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (P x).B.mayUse (a x) (c x)) := by
  let past := fun x => (P x).B.past (a x).task
  let r := read past e (fun x => (P x).D.job)
  have hi : HasJob r (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
  have ht : HasArc r (fun u => P u.w) (fun u => a u.w) := ha.capture
  have hs : HasSlots r (fun u => P u.w) := h.capture
  have all := Scan.all (h.toHasSheet.past ha.task)
    (fun x j => decide ((a x).src.val j ≠ 0 → (P x).D.X.Meet (a x).task j →
      (P x).B.openCell j ((a x).src.val j) (c x)))
    (hs.clearTest (c := fun u : Cursor past => c u.w) ht hi hc.capture)
  exact ((ha.code.equal (.const 0)).and all).congr fun _ => (mayUse_eq _ _ _).symm

theorem HasSlots.limits (h : HasSlots e P) (ha : HasArc e P a) :
    HasColumns e (fun x => (P x).B.graph.limit (a x)) := by
  let r := read (fun x => List.finRange (P x).k) e (fun _ i => i.val)
  have hs : HasSlots r (fun u => P u.w) := h.capture
  apply h.cols.columns
  exact hs.limit (a := fun u => a u.w) (c := fun u => u.item) ha.capture (Runs.item _ _ _)

theorem HasSlots.permissions (h : HasSlots e P) (ha : HasArc e P a) :
    HasColumns e (fun x => (P x).B.graph.allowed (a x)) := by
  let r := read (fun x => List.finRange (P x).k) e (fun _ i => i.val)
  have hs : HasSlots r (fun u => P u.w) := h.capture
  apply h.cols.columns
  exact hs.mayUse (a := fun u => a u.w) (c := fun u => u.item) ha.capture (Runs.item _ _ _)

end SAP.Runtime
