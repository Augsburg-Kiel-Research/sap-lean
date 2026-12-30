/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeListLex

@[expose] public section

/-! Comparing nested lexicographic products of encoded records. -/
namespace SAP.Runtime
open Finset

variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {I : Ω → Type} [∀ x, LinearOrder (I x)] {e : Ω → R} {a : ∀ x, I x ↪ A}
    {s : ∀ x, Finset (I x)}
variable {J : Ω → Type} [∀ x, LinearOrder (J x)] {b : ∀ x, J x ↪ B}

def lexCode {α β A B : Type} (a : α ↪ A) (b : β ↪ B) : α ×ₗ β ↪ A × B :=
  ⟨fun z => (a (ofLex z).1,b (ofLex z).2),by
    intro x y he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact ofLex.injective (Prod.ext (a.injective ha) (b.injective hb))⟩

theorem Sorts.lex [DecidableEq A] (h : Sorts e a) (k : Sorts e b) :
    Sorts e (fun x => lexCode (a x) (b x)) := by
  constructor
  intro Γ C _ p z hz i j hi hj
  let l := fun x => (ofLex (i x)).1
  let r := fun x => (ofLex (j x)).1
  have h₁ := h.le p hz (i := r) (j := l) hj.fst hi.fst
  have h₂ := k.le p hz (i := fun x => (ofLex (i x)).2) (j := fun x => (ofLex (j x)).2)
    hi.snd hj.snd
  apply (h₁.compl.disj ((hi.fst.equal hj.fst).conj h₂)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,not_le]
  change ((ofLex (i x)).1 < (ofLex (j x)).1 ∨
    a (p x) (ofLex (i x)).1 = a (p x) (ofLex (j x)).1 ∧ (ofLex (i x)).2 ≤ (ofLex (j x)).2)
    ↔ toLex (ofLex (i x)) ≤ toLex (ofLex (j x))
  rw [(a (p x)).injective.eq_iff,Prod.Lex.toLex_le_toLex]

theorem Sorts.rat (e : Ω → R) : Sorts e (fun _ => Function.Embedding.refl ℚ) := by
  constructor
  intro Γ C _ p z hz i j hi hj
  exact hi.le hj

theorem Sorts.nat (e : Ω → R) : Sorts e (fun _ => Function.Embedding.refl ℕ) := by
  constructor
  intro Γ C _ p z hz i j hi hj
  exact hi.leN hj

end SAP.Runtime
