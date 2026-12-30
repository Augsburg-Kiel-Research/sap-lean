/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepConsistent
public import SAP.CellsSweepProbeSize

@[expose] public section

/-! One pair of nearest qualifying slots answers all interval queries spanning a prescribed anchor. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

structure Reply where
  left : Option ℕ
  right : Option ℕ
deriving DecidableEq

namespace Reply
def valid (l u e : ℕ) (p : ℕ → Prop) (q : Reply) :=
  (∀ t ∈ q.left, l ≤ t ∧ t ≤ e ∧ p t) ∧
  (∀ t ∈ q.right, e ≤ t ∧ t ≤ u ∧ p t) ∧
  (∀ t, l ≤ t → t ≤ e → p t → ∃ s ∈ q.left, t ≤ s) ∧
  (∀ t, e ≤ t → t ≤ u → p t → ∃ s ∈ q.right, s ≤ t)

def nearest (l u e : ℕ) (p : ℕ → Prop) [DecidablePred p] : Reply :=
  let v := (Icc l e).filter p
  let w := (Icc e u).filter p
  ⟨if h : v.Nonempty then some (v.max' h) else none,
   if h : w.Nonempty then some (w.min' h) else none⟩

theorem correct (l u e : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    valid l u e p (nearest l u e p) := by
  let v := (Icc l e).filter p
  let w := (Icc e u).filter p
  have hp : ∀ t ∈ (nearest l u e p).left, t ∈ v := by
    intro t ht
    change t ∈ (if h : v.Nonempty then some (v.max' h) else none) at ht
    split at ht
    · obtain rfl := Option.mem_some_iff.mp ht
      exact max'_mem _ _
    · contradiction
  have hq : ∀ t ∈ (nearest l u e p).right, t ∈ w := by
    intro t ht
    change t ∈ (if h : w.Nonempty then some (w.min' h) else none) at ht
    split at ht
    · obtain rfl := Option.mem_some_iff.mp ht
      exact min'_mem _ _
    · contradiction
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨hh,h'⟩ := mem_filter.mp (hp _ ht)
    exact ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,h'⟩
  · intro t ht
    obtain ⟨hh,h'⟩ := mem_filter.mp (hq _ ht)
    exact ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,h'⟩
  · intro t hl hu h
    have hh : t ∈ v := mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,h⟩
    have hn : v.Nonempty := ⟨_,hh⟩
    refine ⟨v.max' hn,?_,le_max' _ _ hh⟩
    simp [nearest,show ((Icc l e).filter p).Nonempty from hn,v]
  · intro t hl hu h
    have hh : t ∈ w := mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,h⟩
    have hn : w.Nonempty := ⟨_,hh⟩
    refine ⟨w.min' hn,?_,min'_le _ _ hh⟩
    simp [nearest,show ((Icc e u).filter p).Nonempty from hn,w]

def yes (q : Reply) (s t : ℕ) := (∃ i ∈ q.left, s ≤ i) ∨ ∃ i ∈ q.right, i ≤ t

instance (q : Reply) (s t : ℕ) : Decidable (q.yes s t) := by unfold yes; infer_instance

variable {l u e : ℕ} {p : ℕ → Prop} {q : Reply}

theorem valid.hull (h : valid l u e p q) {s t : ℕ} (hs : l ≤ s) (ht : t ≤ u)
    (hl : s ≤ e) (hu : e ≤ t) : q.yes s t ↔ ∃ j, s ≤ j ∧ j ≤ t ∧ p j := by
  constructor
  · rintro (⟨j,hj,h'⟩|⟨j,hj,h'⟩)
    · exact ⟨j,h',(h.1 _ hj).2.1.trans hu,(h.1 _ hj).2.2⟩
    exact ⟨j,hl.trans (h.2.1 _ hj).1,h',(h.2.1 _ hj).2.2⟩
  rintro ⟨j,hj,hj',hp⟩
  rcases le_total j e with he|he
  · obtain ⟨k,hk,h'⟩ := h.2.2.1 _ (hs.trans hj) he hp
    exact .inl ⟨k,hk,hj.trans h'⟩
  obtain ⟨k,hk,h'⟩ := h.2.2.2 _ he (hj'.trans ht) hp
  exact .inr ⟨k,hk,h'.trans hj'⟩

end Reply

end Scene
end SAP.Quantitative.Saturation
