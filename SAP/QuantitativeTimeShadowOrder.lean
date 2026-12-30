/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimePick

@[expose] public section

/-! Encoding the enlarged instance with support tasks after original tasks. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Rows.Shadow
attribute [local instance] Path.Board.choiceOrder
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

abbrev LabelCode := ℕ × Job × List Job

def shadowEntry (D : Source) (v : Label D.Label) :
    ℕ ×ₗ (D.Label ×ₗ WithBot D.Label) :=
  Sum.elim (fun i => toLex (0,toLex (i,⊥))) (fun e => toLex (1,e)) (ofLex v)

abbrev ExtraOrd (D : Source) := D.Label ×ₗ WithBot D.Label
abbrev ShadowOrd (D : Source) := D.Label ⊕ₗ ExtraOrd D

theorem shadowEntry_le (D : Source) (i j : ShadowOrd D) :
    shadowEntry D i ≤ shadowEntry D j ↔ i ≤ j := by
  rcases Rows.Shadow.cases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases Rows.Shadow.cases j with ⟨j,rfl⟩|⟨j,rfl⟩
  · change toLex (0,toLex (i,(⊥ : WithBot D.Label))) ≤ toLex (0,toLex (j,⊥)) ↔
      toLex (Sum.inl i : D.Label ⊕ ExtraOrd D) ≤ toLex (Sum.inl j)
    simp only [Prod.Lex.toLex_le_toLex,lt_self_iff_false,eq_self,true_and,
      false_or,le_refl,and_true,Sum.Lex.inl_le_inl_iff]
    exact le_iff_lt_or_eq.symm
  · exact iff_of_true (Prod.Lex.toLex_le_toLex.mpr (.inl Nat.zero_lt_one))
      (Sum.Lex.inl_le_inr (β := ExtraOrd D) i j)
  · exact iff_of_false (not_le_of_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl Nat.zero_lt_one)))
      (Sum.Lex.not_inr_le_inl (β := ExtraOrd D) (a := j) (b := (i : ExtraOrd D)))
  · let f : ExtraOrd D := i
    let g : ExtraOrd D := j
    change toLex (1,f) ≤ toLex (1,g) ↔
      toLex (Sum.inr f : D.Label ⊕ ExtraOrd D) ≤ toLex (Sum.inr g)
    simp only [Prod.Lex.toLex_le_toLex,lt_self_iff_false,eq_self,true_and,
      false_or,Sum.Lex.inr_le_inr_iff]

def shadowRecord (D : Source) : ShadowOrd D ↪ LabelCode :=
  let f := lexCode (Function.Embedding.refl ℕ) (lexCode D.key (optKey D))
  ⟨fun i => f (shadowEntry D i),by
    intro i j h
    have hh := f.injective h
    exact le_antisymm ((shadowEntry_le D i j).mp hh.le) ((shadowEntry_le D j i).mp hh.ge)⟩

theorem sortKeys (D : Ω → Source) (e : Ω → R) :
    Sorts e (fun x => (D x).key) := by
  constructor
  intro Γ B _ p z hz i j hi hj
  exact (HasJob.index hi).leN (HasJob.index hj)

theorem sortShadow (D : Ω → Source) (e : Ω → R) :
    Sorts e (fun x => shadowRecord (D x)) := by
  have hh := (Sorts.nat e).lex ((sortKeys D e).lex (sortOpt D e))
  constructor
  intro Γ B _ p z hz i j hi hj
  apply (hh.le p hz (i := fun x => shadowEntry (D (p x)) (i x))
    (j := fun x => shadowEntry (D (p x)) (j x)) hi hj).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using! shadowEntry_le (D (p x)) (i x) (j x)

end Low

end SAP.Runtime
