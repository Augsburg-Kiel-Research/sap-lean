/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPad

@[expose] public section

/-! Assemble the graph for a subproblem, including its noncontiguous slot list. -/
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

variable {ts : ∀ x, List (Fin (P x).m)} {t : ∀ x, Fin (P x).m}
    {v : ∀ x, Option (P x).ν}
    {w : ∀ x, Window.Arc (P x).σ (P x).E (P x).m}

theorem HasClockGraph.window (h : HasClockGraph e P) (hb : HasBoard e (fun x => (P x).D) B)
    (ht : HasDates e ts) : HasClockGraph e (fun x => (P x).window (B x) (ts x)) where
  start := h.start
  vertices := h.vertices
  accept p _ q s hs := h.accept p q (s := s) hs
  edges p _ q t s hn hs := (h.base p q).windowEdges (P := fun x => P (p x))
    (B := fun x => B (p x)) (ts := fun x => ts (p x)) (t := t) (s := s)
    (ht.base (p := p) q) hn hs
  info p _ q a ha := (h.base p q).padded (B := fun x => B (p x))
    (ts := fun x => ts (p x)) (w := a) (hb.cols.base (p := p) q) ha
  allow p _ q i hi := by
    have hc := hb.base p q
    have hv := hc.inside (P := fun x => P (p x)) (ts := fun x => ts (p x)) (i := i)
      (ht.base (p := p) q) hi
    have hk := hc.cols.columns (fun x _ => decide (Window.Inside (B (p x)).T (ts (p x)) (i x)))
      hv.capture
    exact hk.both (h.allow p q (i := i) hi) hc.cols
  states := by
    have hs : Scan e (fun x => (P x).A.states.map some) (fun x => singletonKey (P x).obs) :=
      Scan.mapTo h.states _ _ (Runs.item _ _ _).single
    exact Scan.cons hs (i := fun _ => none) (.const [])
  permits p _ q i v hi hv := (h.base p q).padPermit (P := fun x => P (p x))
    (i := i) (v := v) (hb.cols.base (p := p) q) hi hv

end SAP.Runtime
