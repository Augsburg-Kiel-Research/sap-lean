/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostExpand

@[expose] public section

/-! A sum record contains exactly one of two component records. -/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

def disjKey {I J A B : Type} (a : I ↪ A) (b : J ↪ B) : (I ⊕ J) ↪ List A × List B where
  toFun x := (singletonKey a x.getLeft?,singletonKey b x.getRight?)
  inj' := by
    intro x y he
    have hl := (singletonKey a).injective (Prod.mk.inj he).1
    have hr := (singletonKey b).injective (Prod.mk.inj he).2
    cases x <;> cases y <;> simp_all

variable {I J : Ω → Type} {A B C : Type} [Code A] [Code B] [Code C]
    {a : ∀ x, I x ↪ A} {b : ∀ x, J x ↪ B} {z : ∀ x, I x ⊕ J x}

abbrev HasSum (e : Ω → R) (a : ∀ x, I x ↪ A) (b : ∀ x, J x ↪ B)
    (z : ∀ x, I x ⊕ J x) :=
  Runs e (fun x => disjKey (a x) (b x) (z x))

theorem HasSum.byCases [Inhabited C] (h : HasSum e a b z)
    (f : ∀ x, I x ⊕ J x → C)
    (hl : Runs (read (fun x => (z x).getLeft?.toList) e (fun x => a x))
      (fun u => f u.w (Sum.inl u.item)))
    (hr : Runs (read (fun x => (z x).getRight?.toList) e (fun x => b x))
      (fun u => f u.w (Sum.inr u.item))) :
    Runs e (fun x => f x (z x)) := by
  have ha : Scan e (fun x => (z x).getLeft?.toList) (fun x => a x) := h.fst
  have hb : Scan e (fun x => (z x).getRight?.toList) (fun x => b x) := h.snd
  have hu := Scan.map ha (fun x i => f x (Sum.inl i)) hl
  have hv := Scan.map hb (fun x i => f x (Sum.inr i)) hr
  apply ((Runs.append hu hv).headD (Runs.const default)).congr
  intro x
  dsimp only
  cases z x <;> rfl

end SAP.Runtime
