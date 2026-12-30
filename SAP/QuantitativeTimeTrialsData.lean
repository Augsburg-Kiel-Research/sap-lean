/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeConstant
public import SAP.CostWho
public import SAP.CellsTimeMarkSolve
public import SAP.CostPowers

@[expose] public section

/-! The data used by a marked-band trial. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {E : Ω → Type} {a : ∀ x, E x ↪ A}
    {P : ∀ x, Slots.Trial (D x).Label (E x) (m x)} {n : Ω → ℤ}
    {u : ∀ x, Slots.Result (D x).Label (E x)}


theorem Timing.standard (h : Timing e D T) : HasSchedule e D T :=
  ⟨h.data,h.times,h.ids,h.first,h.last⟩

abbrev HasResult (e : Ω → R) (D : Ω → Source) (a : ∀ x, E x ↪ A)
    (u : ∀ x, Slots.Result (D x).Label (E x)) :=
  Runs e (fun x => ((u x).marks.map (a x),(D x).answer (u x).body))

structure HasTrial (e : Ω → R) (D : Ω → Source) (T : ∀ x, Schedule (D x).X (m x))
    (a : ∀ x, E x ↪ A) (P : ∀ x, Slots.Trial (D x).Label (E x) (m x)) : Prop where
  times : HasSchedule e D T
  choices : Scan e (fun x => (P x).choices) (fun x => a x)
  permit : HasTab e D (fun x => (P x).permit)
  info : ∀ {Γ : Type 1} {B : Type} [Code B] (p : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (p y)) → ∀ {i : ∀ y, E (p y)},
      Runs z (fun y => a (p y) (i y)) →
      Runs z (fun y => ((P (p y)).time (i y)).val) ∧
      Runs z (fun y => (P (p y)).allow (i y)) ∧
      Runs z (fun y => (P (p y)).gain (i y))
  gap : ∀ {Γ : Type 1} {B : Type} [Code B] (p : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (p y)) → ∀ {i j : ∀ y, Option (E (p y))},
      HasMaybe z (fun y => a (p y)) i → HasMaybe z (fun y => a (p y)) j →
      Runs z (fun y => (P (p y)).gap (i y) (j y))

theorem HasTrial.pull (h : HasTrial e D T a P) (p : Γ → Ω) {z : Γ → B}
    (hz : Runs z (fun y => e (p y))) :
    HasTrial z (fun y => D (p y)) (fun y => T (p y)) (fun y => a (p y)) (fun y => P (p y)) where
  times := h.times.base p hz
  choices := h.choices.base (p := p) hz
  permit := h.permit.base (p := p) hz
  info q _ hq _ hi := h.info (p ∘ q) (hz.base (p := q) hq) hi
  gap q _ hq _ _ hi hj := h.gap (p ∘ q) (hz.base (p := q) hq) hi hj

theorem HasTrial.capture (h : HasTrial e D T a P) {I : Ω → Type} {v : ∀ x, List (I x)}
    {b : ∀ x, I x → B} :
    HasTrial (read v e b) (fun y => D y.w) (fun y => T y.w) (fun y => a y.w) (fun y => P y.w) :=
  h.pull Cursor.w (Runs.input _).fst

end Low

end SAP.Runtime
