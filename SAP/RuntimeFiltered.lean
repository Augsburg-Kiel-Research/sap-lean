/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeVector

@[expose] public section

/-! # Menus over permitted columns -/
namespace SAP.Runtime
open Cells Policy

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}



theorem Runs.choices {A : Type} [Code A] (h : Runs e k)
    (test : ∀ x, Fin (k x) → Bool) (out : ∀ x, Fin (k x) → A)
    (hp : ∀ {Γ : Type 1} {S : Type} [Code S] (p : Γ → Ω) {r : Γ → S},
      Runs r (fun x => e (p x)) →
      ∀ {j : ∀ x, Fin (k (p x))}, Runs r (fun x => (j x).val) →
      Runs r (fun x => test (p x) (j x)))
    (hf : ∀ {Γ : Type 1} {S : Type} [Code S] (p : Γ → Ω) {r : Γ → S},
      Runs r (fun x => e (p x)) →
      ∀ {j : ∀ x, Fin (k (p x))}, Runs r (fun x => (j x).val) →
      (∀ x, test (p x) (j x)) → Runs r (fun x => out (p x) (j x))) :
    Runs e (fun x => ((List.finRange (k x)).filter (test x)).map (out x)) := by
  let l := fun x => List.finRange (k x)
  let c := read l e (fun _ i => i.val)
  let menu := fun x => (l x).filter (test x)
  let r := read menu e (fun _ i => i.val)
  have hc : Runs c (fun u => u.item.val) := Runs.item _ _ _
  have hr : Runs r (fun u => u.item.val) := Runs.item _ _ _
  have hs := Scan.filter h.finRange test
    (hp Cursor.w (Runs.input c).fst (j := fun u => u.item) hc)
  apply Scan.map hs
  exact hf Cursor.w (Runs.input r).fst (j := fun u => u.item) hr
    (fun u => (List.mem_filter.mp u.mem).2)

end SAP.Runtime
