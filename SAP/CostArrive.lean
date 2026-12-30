/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostClockChart
public import SAP.CostBack

@[expose] public section

/-! The simultaneous-arrival algorithm runs in polynomial time on finite transition tables. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

omit [Code V] in
theorem HasClockGraph.project (hb : HasBoard e (fun x => (P x).D) B)
    {z : ∀ x, ((P x).chart (B x)).Output}
    (h : Runs e (fun x => ((P x).chart (B x)).result (z x))) :
    Runs e (fun x => (P x).result (SlotGraph.result (z x))) := by
  have hr : Scan e (fun x => (z x).route) (fun x => (P x).arc) := h.fst
  have ht : Scan e (fun x => SlotGraph.read (z x).route) (fun x => (P x).edge) :=
    Scan.options hr (fun _ => Sum.getRight?) (Runs.item _ _ _).snd
  have hc := hb.timeslots.restoreTab (f := fun x j => ((z x).cell j).map Fin.val) h.snd.fst
  have ha := hb.timeslots.project (u := fun x => (z x).cell) (a := fun x => (z x).addr) h.snd.snd
  exact ht.pair (hc.pair ha)

theorem HasClockGraph.solve [DecidableEq S] [DecidableEq F] [DecidableEq V]
    (h : HasClockGraph e P) (hb : HasBoard e (fun x => (P x).D) B)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasMaybe e (fun x => (P x).result)
      (fun x => (P x).A.solve (P x).G (B x) (bounds x) η hp hu) := by
  let L := fun x => ((P x).A.machine.solve (P x).G.diagram (SlotGraph.board (B x))
    (SlotGraph.bounds _ (bounds x)) η hp hu).toList
  have hm := HasObserver.solve (P := fun x => (P x).observer (B x))
    (B := fun x => SlotGraph.board (B x)) (h.observer hb) hb.expanded
    (fun x => SlotGraph.bounds _ (bounds x)) η hp hu
  let d := read L e (fun x => ((P x).chart (B x)).result)
  have hc : HasBoard d (fun u => (P u.w).D) (fun u => B u.w) := hb.capture
  apply HasMaybe.map hm (fun _ => SlotGraph.result)
  exact HasClockGraph.project (P := fun u : Cursor L => P u.w) hc (z := fun u => u.item)
    (Runs.item _ _ _)

end SAP.Runtime
