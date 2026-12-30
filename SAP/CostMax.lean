/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeArgmax

@[expose] public section

/-! The same first-maximum procedure computes Mathlib's list argmax,
including ties. Its proof does not require decidable equality on labels. -/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

theorem Scan.argmax {I : Ω → Type} {A : Type} [Code A] [Inhabited A]
    {l : ∀ x, List (I x)} {f : ∀ x, I x → A}
    (h : Scan e l f) (v : ∀ x, I x → ℚ)
    (k : Runs (read l e f) (fun u => v u.w u.item)) (a : ∀ x, I x)
    (ha : ∀ x, a x ∈ (l x).argmax (v x)) : Runs e (fun x => f x (a x)) :=
  ((h.maxRecord v k).getD (.const default)).congr fun x => by
    rw [show (l x).argmax (v x) = some (a x) from ha x]
    rfl

end SAP.Runtime
