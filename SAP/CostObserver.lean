/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostDiagram
public import SAP.RuntimeSceneLists

@[expose] public section

/-! Attach a backward finite-state computation to the diagram. A transition announces a suffix state. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}

structure Observer (S F V : Type) where
  G : Chart S F
  ν : Type
  [dv : DecidableEq ν]
  obs : ν ↪ V
  A : Reverse G.D.Label G.E ν G.k

attribute [instance] Observer.dv
namespace Observer
variable (P : Observer S F V)

abbrev code := singletonKey P.obs
abbrev joint : Chart (S × List V) (Job × F × V) where
  D := P.G.D
  σ := P.G.σ × Option P.ν
  E := Reverse.Arc P.G.D.Label P.G.E P.ν
  k := P.G.k
  key := P.G.key.prodMap P.code
  edge := P.G.D.key.prodMap (P.G.edge.prodMap P.obs)
  G := P.A.diagram P.G.G

end Observer

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → Observer S F V}

structure HasObserver (e : Ω → R) (P : Ω → Observer S F V) : Prop where
  chart : HasChart e (fun x => (P x).G)
  cols : Runs e (fun x => (P x).G.k)
  states : Scan e (fun x => (P x).A.states) (fun x => (P x).obs)
  last : Runs e (fun x => (P x).obs (P x).A.last)
  step : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).G.D.Label} {a : ∀ x, (P (p x)).G.E} {v : ∀ x, (P (p x)).ν},
      HasJob r (fun x => (P (p x)).G.D) i → HasArcKey r (fun x => (P (p x)).G) a →
      Runs r (fun x => (P (p x)).obs (v x)) →
      Runs r (fun x => (P (p x)).obs ((P (p x)).A.back (i x) (a x) (v x))) ∧
      HasColumns r (fun x => (P (p x)).A.test (i x) (a x) (v x))

theorem HasObserver.base (h : HasObserver e P) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasObserver r (fun x => P (p x)) where
  chart := h.chart.base p k
  cols := h.cols.base (p := p) k
  states := h.states.base (p := p) k
  last := h.last.base (p := p) k
  step q _ hk _ _ _ hi ha hv := h.step (p ∘ q) (k.base (p := q) hk) hi ha hv

end SAP.Runtime
