/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBoard
public import SAP.CellsTimeMaybe
public import SAP.QuantitativeTimeOrder
public import SAP.CellsArrivalOutput

@[expose] public section

/-! Input records of the simultaneous-arrival machine. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low

structure ClockGraph (S F V : Type) where
  D : Source
  m : ℕ
  k : ℕ
  σ : Type
  E : Type
  ν : Type
  [ds : DecidableEq σ]
  [de : DecidableEq E]
  [dv : DecidableEq ν]
  key : σ ↪ S
  edge : E ↪ F
  obs : ν ↪ V
  G : SlotGraph D.Label σ E m k 0
  A : Arrival D.Label E ν k

attribute [instance] ClockGraph.ds ClockGraph.de ClockGraph.dv

namespace ClockGraph
variable (P : ClockGraph S F V)

abbrev Output := Network.Solution P.D.Label P.E P.k

def result (z : P.Output) :=
  (z.route.map P.edge,P.D.tab (fun i => (z.cell i).map Fin.val),
    P.D.answer ⟨assigned z.cell,z.addr⟩)

end ClockGraph

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

structure HasClockGraph (e : Ω → R) (P : Ω → ClockGraph S F V) : Prop where
  start : Runs e (fun x => (P x).key (P x).G.start)
  vertices : Scan e (fun x => (P x).G.vertices) (fun x => (P x).key)
  accept : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {s : ∀ x, (P (p x)).σ}, Runs r (fun x => (P (p x)).key (s x)) →
      Runs r (fun x => (P (p x)).G.accepts (s x))
  edges : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {t : ∀ x, Fin (P (p x)).m} {s : ∀ x, (P (p x)).σ},
      Runs r (fun x => (t x).val) → Runs r (fun x => (P (p x)).key (s x)) →
      Scan r (fun x => (P (p x)).G.edges (t x) (s x)) (fun x => (P (p x)).edge)
  info : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {a : ∀ x, (P (p x)).E}, Runs r (fun x => (P (p x)).edge (a x)) →
      Runs r (fun x => (P (p x)).key ((P (p x)).G.dst (a x))) ∧
      Runs r (fun x => (P (p x)).G.reward (a x)) ∧
      Runs r (fun x => ((P (p x)).G.time (a x)).val) ∧
      HasColumns r (fun x => (P (p x)).G.offer (a x)) ∧
      Runs r (fun x => (P (p x)).obs ((P (p x)).A.observe (a x)))
  allow : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label}, HasJob r (fun x => (P (p x)).D) i →
      HasColumns r (fun x => (P (p x)).G.allow (i x))
  states : Scan e (fun x => (P x).A.states) (fun x => (P x).obs)
  permits : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label} {v : ∀ x, (P (p x)).ν},
      HasJob r (fun x => (P (p x)).D) i → Runs r (fun x => (P (p x)).obs (v x)) →
      HasColumns r (fun x => (P (p x)).A.allow (i x) (v x))

end SAP.Runtime
