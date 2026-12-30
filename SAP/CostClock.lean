/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostWho
public import SAP.CostObserver

@[expose] public section

/-! Each transition records either an arriving job or an edge of the original slot graph. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots

namespace ClockGraph
variable (P : ClockGraph S F V) (B : Board P.D.X P.m P.k)

abbrev Arc := SlotGraph.Arc P.D.Label P.σ P.E
abbrev left := P.D.key.prodMap P.key
abbrev arc := disjKey P.left P.edge

abbrev chart : Chart S (List (Job × S) × List F) where
  D := P.D.expanded B.T
  σ := P.σ
  E := P.Arc
  key := P.key
  edge := P.arc
  k := P.k
  G := P.G.diagram

abbrev observer : Observer S (List (Job × S) × List F) (List V) where
  G := P.chart B
  ν := Option P.ν
  obs := singletonKey P.obs
  A := P.A.machine

end ClockGraph

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

theorem HasClockGraph.base (h : HasClockGraph e P) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasClockGraph r (fun x => P (p x)) where
  start := h.start.base (p := p) k
  vertices := h.vertices.base (p := p) k
  accept q _ hk _ hs := h.accept (p ∘ q) (k.base (p := q) hk) hs
  edges q _ hk _ _ hi hs := h.edges (p ∘ q) (k.base (p := q) hk) hi hs
  info q _ hk _ ha := h.info (p ∘ q) (k.base (p := q) hk) ha
  allow q _ hk _ hi := h.allow (p ∘ q) (k.base (p := q) hk) hi
  states := h.states.base (p := p) k
  permits q _ hk _ _ hi hv := h.permits (p ∘ q) (k.base (p := q) hk) hi hv

theorem HasClockGraph.capture (h : HasClockGraph e P) {A : Type} [Code A]
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    HasClockGraph (read l e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

abbrev HasClockArc (e : Ω → R) (P : Ω → ClockGraph S F V) (a : ∀ x, (P x).Arc) :=
  HasSum e (fun x => (P x).left) (fun x => (P x).edge) a

end SAP.Runtime
