/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostRun
public import SAP.CellsTimeTests
public import SAP.CellsMixed
public import SAP.QuantitativeTimeEdgeMenu
public import SAP.CostScalars

@[expose] public section

/-! Explicit data records for the time, state, controller and interval dimensions of the mixed comparison. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

structure MixedCase where
  D : Source
  m : ℕ
  T : Schedule D.X m
  r : ℚ
  nonneg : 0 ≤ r
  small : 2*r ≤ D.X.capacity
  a : ℕ

abbrev MixItem := Job × ℚ × ℕ × ℕ
abbrev MixFrame := List MixItem × List MixItem
abbrev MixNode := ℕ × MixFrame
abbrev MixRow := MixNode × List MixNode × Output

namespace MixedCase
variable (P : MixedCase)
abbrev Item := Menu.Item P.D.X P.r P.m
abbrev C := Menu.controls P.T P.r P.nonneg
abbrev N := P.C.sweep P.T
abbrev F := P.C.profile P.D.X P.m
abbrev L (g : ℤ) := P.F.rule P.T P.r P.small P.a g
abbrev Frame := Controls.Frame P.Item
abbrev State := Controls.State P.Item P.m
abbrev Arc := Controls.Arc P.Item P.m
abbrev Row := Controls.Record P.D.Label P.Item P.m

def item : P.Item ↪ MixItem where
  toFun j := (P.D.job j.1,j.2.1.val,j.2.2.1.val,j.2.2.2.val)
  inj' _ _ h :=
    Prod.ext (P.D.job_inj (Prod.mk.inj h).1)
      (Prod.ext (Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Prod.ext (Fin.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1)
          (Fin.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)))

abbrev opt := singletonKey P.item

def frame : P.Frame ↪ MixFrame where
  toFun f := (P.opt (f false),P.opt (f true))
  inj' _ _ h := by
    funext d
    cases d
    · exact P.opt.injective (Prod.mk.inj h).1
    · exact P.opt.injective (Prod.mk.inj h).2

abbrev key := (tickKey (P.m+1)).prodMap P.frame
abbrev edge := (tickKey P.m).prodMap P.frame

def saved (b : P.Row) : MixRow := (P.key b.enter,b.steps.map P.edge,P.D.answer b.body)

abbrev clock (g : ℤ) (s t : P.State) : ClockGraph MixNode MixNode Bool where
  D := P.D
  m := P.m
  k := (P.L g).k
  σ := P.State
  E := P.Arc
  ν := Bool
  key := P.key
  edge := P.edge
  obs := Function.Embedding.refl _
  G := ⟨s,fun v => decide (v = t),P.N.vertices,P.N.covered,P.N.edges,P.N.time,
    P.N.timestamp,P.N.dst,(P.L g).allow,(P.L g).offer,fun _ _ => false,P.N.reward⟩
  A := ⟨[false,true],by intro b; cases b <;> simp,fun _ => false,fun _ _ _ => true⟩

end MixedCase

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}

structure HasMixed (e : Ω → R) (P : Ω → MixedCase) : Prop where
  schedule : HasSchedule e (fun x => (P x).D) (fun x => (P x).T)
  radius : Runs e (fun x => (P x).r)
  shift : Runs e (fun x => (P x).a)

theorem HasMixed.base (h : HasMixed e P) (p : Γ → Ω) {z : Γ → S}
    (k : Runs z (fun x => e (p x))) : HasMixed z (fun x => P (p x)) :=
  ⟨h.schedule.base p k,h.radius.base (p := p) k,h.shift.base (p := p) k⟩

theorem HasMixed.capture (h : HasMixed e P) {I : Ω → Type} {v : ∀ x, List (I x)}
    {a : ∀ x, I x → A} : HasMixed (read v e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

abbrev HasMixItem (e : Ω → R) (P : Ω → MixedCase) (j : ∀ x, (P x).Item) :=
  Runs e (fun x => (P x).item (j x))
abbrev HasMixPick (e : Ω → R) (P : Ω → MixedCase) (z : ∀ x, Option (P x).Item) :=
  HasMaybe e (fun x => (P x).item) z
abbrev HasMixFrame (e : Ω → R) (P : Ω → MixedCase) (f : ∀ x, (P x).Frame) :=
  Runs e (fun x => (P x).frame (f x))
abbrev HasMixArc (e : Ω → R) (P : Ω → MixedCase) (b : ∀ x, (P x).Arc) :=
  Runs e (fun x => (P x).edge (b x))
abbrev HasMixKey (e : Ω → R) (P : Ω → MixedCase) (s : ∀ x, (P x).State) :=
  Runs e (fun x => (P x).key (s x))
abbrev HasMixRow (e : Ω → R) (P : Ω → MixedCase) (r : ∀ x, (P x).Row) :=
  Runs e (fun x => (P x).saved (r x))
abbrev HasMixRows (e : Ω → R) (P : Ω → MixedCase) (rs : ∀ x, List (P x).Row) :=
  Scan e rs (fun x => (P x).saved)

end SAP.Runtime
