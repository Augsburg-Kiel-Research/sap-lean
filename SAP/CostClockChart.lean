/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostClockEdges
public import SAP.CostClockInfo
public import SAP.CostClockObserve
public import SAP.CostReverse

@[expose] public section

/-! Compose forward slot transitions and backward observations. -/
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

theorem HasClockGraph.chart (h : HasClockGraph e P) (hb : HasBoard e (fun x => (P x).D) B) :
    HasChart e (fun x => (P x).chart (B x)) where
  data := hb.timeslots.expanded
  start := h.start
  vertices := h.vertices
  accept p _ q s hs := h.accept p q (s := s) hs
  edges p _ q i s hi hs :=
    (h.base p q).arcs (hb.base p q) (j := i) (s := s) hi hs
  info p _ q a ha :=
    (h.base p q).labels (hb.base p q) (a := a) ha

theorem HasClockGraph.observer (h : HasClockGraph e P) (hb : HasBoard e (fun x => (P x).D) B) :
    HasObserver e (fun x => (P x).observer (B x)) where
  chart := h.chart hb
  cols := hb.cols
  states := by
    have hs : Scan e (fun x => (P x).A.states.map some) (fun x => singletonKey (P x).obs) :=
      Scan.mapTo h.states _ _ (Runs.item _ _ _).single
    exact Scan.cons hs (i := fun _ => none) (.const [])
  last := .const []
  step p _ q i a v _ ha hv := by
    have hr := (h.base p q).rewind (hb.base p q).cols (j := i) (a := a) (v := v) ha hv
    exact ⟨hr.fst,hr.snd⟩

end SAP.Runtime
