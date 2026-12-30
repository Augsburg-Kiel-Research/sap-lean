/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeFlags

@[expose] public section

/-! The two-channel backward machine and recovery of ordinary task labels. -/
namespace SAP.Runtime
open Cells


open Bundles Quantitative.Path.Slots
open scoped Low
set_option synthInstance.maxSize 512
variable {S F V : Type}

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}
    {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {W : ∀ x, (P x).E → Fin 2 → Bool} {a : ∀ x, (P x).Arc}
    {j : ∀ x, Label (P x).D.Label (P x).m}
    {v : ∀ x, Expiry (P x).m 2}

theorem HasExpiry.ready {m k t : Ω → ℕ} {u : ∀ x, Expiry (m x) (k x)}
    (h : HasExpiry e u) (hk : Runs e k) (ht : Runs e t) :
    Runs e (fun x => decide (∀ j, (u x j).val ≤ t x)) := by
  let c := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hc : Runs c (fun u => u.item.val) := Runs.item _ _ _
  have hx : HasExpiry c (fun y => u y.w) := h.capture
  apply hk.forallFin
  exact (hx.apply (c := fun y => y.item) hc).leN ht.capture


theorem HasFlags.observer (h : HasFlags e P W) (hg : HasClockGraph e P)
    (hb : HasBoard e (fun x => (P x).D) B) :
    HasObserver e (fun x => (P x).witness (W x) (B x)) where
  chart := hg.chart hb
  cols := hb.cols
  states := hb.times.expirations 2
  last := hb.times.cons hb.times.single
  step p _ q i a v hi ha hv := by
    have hc := hb.base p q
    have hh := (h.base p q).update (j := i) (a := a) (v := v) hc hi ha hv
    have ht := hc.expanded.last.apply hi
    have hu := hh.ready (.const 2) ht
    exact ⟨hh,hc.cols.columns _ hu.capture⟩

theorem HasFlags.solve [DecidableEq S] [DecidableEq F]
    (h : HasFlags e P W) (hg : HasClockGraph e P) (hb : HasBoard e (fun x => (P x).D) B)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasMaybe e (fun x => (P x).result)
      (fun x => ((P x).flagged (W x)).solve (B x) (bounds x) η hp hu) := by
  let L := fun x => (((P x).witness (W x) (B x)).A.solve (P x).G.diagram (SlotGraph.board (B x))
    (SlotGraph.bounds _ (bounds x)) η hp hu).toList
  have hm := HasObserver.solve (P := fun x => (P x).witness (W x) (B x))
    (B := fun x => SlotGraph.board (B x)) (h.observer hg hb) hb.expanded
    (fun x => SlotGraph.bounds _ (bounds x)) η hp hu
  let d := read L e (fun x => ((P x).chart (B x)).result)
  have hc : HasBoard d (fun u => (P u.w).D) (fun u => B u.w) := hb.capture
  apply HasMaybe.map hm (fun _ => SlotGraph.result)
  exact HasClockGraph.project (P := fun u : Cursor L => P u.w) hc (z := fun u => u.item)
    (Runs.item _ _ _)

end SAP.Runtime
