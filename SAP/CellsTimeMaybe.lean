/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeNext

@[expose] public section

/-! An optional mark is represented by a list with zero or one record. -/
namespace SAP.Runtime
open Cells


variable {Ω : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {I J : Ω → Type} {a : ∀ x, I x → A} {b : ∀ x, J x → B}
    {p q : ∀ x, Option (I x)} {l : ∀ x, List (J x)}

abbrev HasMaybe (e : Ω → R) (a : ∀ x, I x → A) (q : ∀ x, Option (I x)) :=
  Scan e (fun x => (q x).toList) a

theorem HasMaybe.elim (h : HasMaybe e a q) {v : Ω → B} (d : Runs e v)
    (f : ∀ x, I x → B) (k : Runs (read (fun x => (q x).toList) e a)
      (fun u => f u.w u.item)) :
    Runs e (fun x => (q x).elim (v x) (f x)) := by
  apply ((Scan.map h f k).headD d).congr
  intro x
  dsimp only
  cases q x <;> rfl

theorem HasMaybe.or (h : HasMaybe e a q) (g : HasMaybe e a p) :
    HasMaybe e a (fun x => (q x).or (p x)) := by
  apply (((Scan.count h).equal (.const 0)).branch g h).congr
  intro x
  dsimp only
  cases q x <;> rfl

theorem Scan.options (h : Scan e l b) (f : ∀ x, J x → Option (I x))
    (hf : HasMaybe (read l e b) (fun u => a u.w) (fun u => f u.w u.item)) :
    Scan e (fun x => (l x).filterMap (f x)) a := by
  apply (Scan.bind h (fun x i => (f x i).toList) a hf).congr
  intro x
  dsimp only
  exact congrArg (List.map (a x)) (by
    induction l x with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons,List.filterMap_cons]
      cases f x j <;> simp [ih])

end SAP.Runtime
