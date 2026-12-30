/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTrialsScore

@[expose] public section

/-! Choosing the highest score among the finitely many lane counts. -/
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


theorem HasTrial.choose (h : HasTrial e D T a P) {J : Type} (l : List J)
    {f : ∀ x, J → Slots.Result (D x).Label (E x)} (hu : HasResult e D a u)
    (hf : ∀ j, HasResult e D a (fun x => f x j)) :
    HasResult e D a (fun x => Slots.Trial.choose (D x).X (P x) (u x) (l.map (f x))) := by
  induction l with
  | nil => exact hu
  | cons j l ih =>
    apply (((h.score (hf j)).le (h.score ih)).branch ih (hf j)).congr
    intro x
    simp only [List.map_cons,Slots.Trial.choose]
    split <;> rfl

end Low

end SAP.Runtime
