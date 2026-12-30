/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBoxed
public import SAP.CellsTimeVerify

@[expose] public section

/-! The explicit placements are recovered from the planner's chosen arcs and merged with the boxed jobs. -/
namespace SAP.Runtime
open Cells


open Fixed.Config

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → Sheet}
    {C : ∀ x, Fixed.Config (P x).D.X (P x).m (P x).k}
    {l : ∀ x, List (P x).B.Arc}
    {w : ∀ x, Graph.W (P x).D.Label (P x).B.Arc (P x).k}

theorem Sheet.chosen_lookup (P : Sheet) (l : List P.B.Arc) (i : P.D.Label) :
    ((l.map fun a => (P.D.job a.task,a.code)).lookup (P.D.job i)).getD 0 = P.B.chosen l i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : i = a.task
    · simp [h,Board.chosen,DSA.Sweep.put]
    have hn : P.D.job i ≠ P.D.job a.task := fun he => h (P.D.job_inj he)
    simp [Board.chosen,DSA.Sweep.put,List.lookup_cons,beq_eq_false_iff_ne.mpr hn,h,ih]

theorem HasSheet.chosen (h : HasSheet e P) (hl : Scan e l (fun x => (P x).arc)) :
    HasTab e (fun x => (P x).D) (fun x => (P x).B.chosen (l x)) := by
  let r := read l e (fun x => (P x).arc)
  have ha : HasArc r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht := Scan.map hl (fun x a => ((P x).D.job a.task,a.code)) (ha.task.pair ha.code)
  apply h.gate.data.tab
  apply ((ht.capture.lookup (Runs.item _ _ _)).getD (.const 0)).congr
  intro u
  exact (P u.w).chosen_lookup _ _

theorem HasSheet.explicitAnswer (h : HasSheet e P) (hl : Scan e l (fun x => (P x).arc)) :
    HasAnswer e (fun x => (P x).D) (fun x => (P x).B.explicitAnswer (l x)) :=
  h.gate.decode h.ids (h.chosen hl)

theorem HasSlots.read (h : HasSlots e P)
    (hp : ∀ x, (P x).B.Bounds) (hc : HasConfig e (fun x => (P x).D) C)
    (ht : ∀ x, (C x).T = (P x).B.T) (hw : ∀ x, (C x).width = (P x).B.width)
    (hl : Scan e (fun x => (w x).1) (fun x => (P x).arc))
    (hs : HasPicks e (fun x => (P x).D) (fun x => (w x).2))
    (ho : ∀ x, (C x).ok (w x).2) :
    HasAnswer e (fun x => (P x).D) (fun x => (P x).B.read (C x).η (w x)) :=
  (h.toHasSheet.explicitAnswer hl).combine
    (hc.boxed (B := fun x => (P x).B) ht hw h.lo hp hs ho) hc.data

end SAP.Runtime
