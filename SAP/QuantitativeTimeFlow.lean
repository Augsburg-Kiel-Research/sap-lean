/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTrialsScore
public import SAP.QuantitativeTimeTrialsTiny

@[expose] public section

/-! Encoding the layers, paths and boundary-pair tables of the marked search. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024


structure Flow (A : Type) where
  D : Source
  m : ℕ
  T : Schedule D.X m
  E : Type
  [dec : DecidableEq E]
  σ : Type
  [eq : DecidableEq σ]
  key : E ↪ A
  L : Layers T E σ

attribute [instance] Flow.dec Flow.eq

namespace Flow
variable {A : Type} (P : Flow A)

abbrev Sol := Layers.Solution P.D.Label P.E
abbrev Table := Layers.Table P.D.Label P.E

abbrev SolCode (A : Type) := List A × Output
abbrev TagCode (A : Type) := List A × List A
abbrev RowCode (A : Type) := List (TagCode A × List (SolCode A))

def sol (v : P.Sol) := (v.route.map P.key,P.D.answer v.body)
def someSol (b : Option P.Sol) := b.toList.map P.sol
def pairKey := (singletonKey P.key).prodMap (singletonKey P.key)
def row (g : P.Table) : RowCode A :=
  P.L.keys.map fun z => (P.pairKey z, P.someSol (g z.1 z.2))

end Flow

variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}


abbrev HasNode (e : Ω → R) (F : Ω → Flow A) (i : ∀ x, (F x).E) :=
  Runs e (fun x => (F x).key (i x))
abbrev HasNodes (e : Ω → R) (F : Ω → Flow A) (l : ∀ x, List (F x).E) :=
  Scan e l (fun x => (F x).key)
abbrev HasEnd (e : Ω → R) (F : Ω → Flow A) (s : ∀ x, Option (F x).E) :=
  HasMaybe e (fun x => (F x).key) s
abbrev HasSol (e : Ω → R) (F : Ω → Flow A) (v : ∀ x, (F x).Sol) :=
  Runs e (fun x => (F x).sol (v x))
abbrev HasSomeSol (e : Ω → R) (F : Ω → Flow A) (v : ∀ x, Option (F x).Sol) :=
  HasMaybe e (fun x => (F x).sol) v
abbrev HasStore (e : Ω → R) (F : Ω → Flow A) (g : ∀ x, (F x).Table) :=
  Runs e (fun x => (F x).row (g x))

structure HasFlow (e : Ω → R) (F : Ω → Flow A) : Prop where
  timed : HasSchedule e (fun x => (F x).D) (fun x => (F x).T)
  nodes : HasNodes e F (fun x => (F x).L.edges)
  permit : HasTab e (fun x => (F x).D) (fun x => (F x).L.permit)
  info : ∀ {Γ : Type 1} {B : Type} [Code B] (p : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (p y)) → ∀ {i : ∀ y, (F (p y)).E},
      HasNode z (fun y => F (p y)) i →
      Runs z (fun y => ((F (p y)).L.time (i y)).val) ∧
      Runs z (fun y => (F (p y)).L.tag (i y)) ∧
      Runs z (fun y => (F (p y)).L.gain (i y))
  linked : ∀ {Γ : Type 1} {B : Type} [Code B] (p : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (p y)) → ∀ {i j : ∀ y, (F (p y)).E},
      HasNode z (fun y => F (p y)) i → HasNode z (fun y => F (p y)) j →
      Runs z (fun y => decide ((F (p y)).L.dst (i y) = (F (p y)).L.src (j y)))

theorem HasFlow.pull (h : HasFlow e F) (p : Γ → Ω) {z : Γ → B}
    (hz : Runs z (fun y => e (p y))) : HasFlow z (fun y => F (p y)) where
  timed := h.timed.base p hz
  nodes := h.nodes.base (p := p) hz
  permit := h.permit.base (p := p) hz
  info q _ hq _ hi := h.info (p ∘ q) (hz.base (p := q) hq) hi
  linked q _ hq _ _ hi hj := h.linked (p ∘ q) (hz.base (p := q) hq) hi hj

theorem HasFlow.capture (h : HasFlow e F) {I : Ω → Type} {v : ∀ x, List (I x)}
    {b : ∀ x, I x → B} :
    HasFlow (read v e b) (fun y => F y.w) :=
  h.pull Cursor.w (Runs.input _).fst

end Low

end SAP.Runtime
