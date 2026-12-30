/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRegions

@[expose] public section

/-!
# A separator for variable profiles

An arc carries a width and either a task witnessed at its slot or
a zero-height mark occupying just that slot. Every slot gets a mark,
including those where no task attains its minimum. Thus the comparison
is a single set with at most one element per slot. The two nearest
boundary arcs impose the path transitions and height conditions.
-/
namespace SAP.Quantitative.Path

structure Arc (σ : Type) where
  src : σ
  dst : σ
  first : ℕ
  time : ℕ
  last : ℕ
  left : first ≤ time
  right : time ≤ last
  top : ℚ
  depth : ℚ

namespace Arc
variable {σ : Type} (i j : Arc σ)

def Hits (t : ℕ) := i.first ≤ t ∧ t ≤ i.last

def Meet := i.first ≤ j.last ∧ j.first ≤ i.last

def Before : Prop :=
  j.last < i.time ∧ i.top ≤ j.top ∧
  (i.first ≤ j.last → i.top < j.top ∧ i.depth ≤ j.top) ∧
  (j.time+1 = i.time → j.dst = i.src)

def After : Prop :=
  i.time < j.first ∧ i.top ≤ j.top ∧
  (j.first ≤ i.last → i.top < j.top ∧ i.depth ≤ j.top) ∧
  (i.time+1 = j.time → i.dst = j.src)

def Side := i.Before j ∨ i.After j
def OK := i.Side j ∨ j.Side i

instance [DecidableEq σ] : Decidable (i.Before j) := by unfold Before; infer_instance
instance [DecidableEq σ] : Decidable (i.After j) := by unfold After; infer_instance

variable {i j} {k : Arc σ}

theorem Before.lt (h : i.Before j) : j.time < i.time := j.right.trans_lt h.1
theorem After.lt (h : i.After j) : i.time < j.time := h.1.trans_le j.left

theorem Before.trans (h : i.Before j) (g : j.Before k) : i.Before k := by
  refine ⟨g.1.trans h.lt,h.2.1.trans g.2.1,?_,?_⟩
  · intro hm
    obtain ⟨hp,hq⟩ := h.2.2.1 ((hm.trans g.1.le).trans j.right)
    exact ⟨hp.trans_le g.2.1,hq.trans g.2.1⟩
  · intro e; have := h.lt; have := g.lt; omega

theorem After.trans (h : i.After j) (g : j.After k) : i.After k := by
  refine ⟨h.lt.trans g.1,h.2.1.trans g.2.1,?_,?_⟩
  · intro hm
    obtain ⟨hp,hq⟩ := h.2.2.1 ((j.left.trans g.1.le).trans hm)
    exact ⟨hp.trans_le g.2.1,hq.trans g.2.1⟩
  · intro e; have := h.lt; have := g.lt; omega

theorem apart (h : i.Before j) (g : i.After k) : j.OK k := by
  have hh := h.1.trans g.1
  have he : j.time + 1 ≠ k.time := by have := h.lt; have := g.lt; omega
  rcases le_total j.top k.top with hp | hp
  · exact Or.inl (Or.inr ⟨h.lt.trans g.1,hp,fun b => (hh.not_ge b).elim,fun b => (he b).elim⟩)
  · exact Or.inr (Or.inl ⟨h.1.trans g.lt,hp,fun b => (hh.not_ge b).elim,fun b => (he b).elim⟩)

theorem partition (h : i.OK j) (he : i.top ≤ j.top) : i.Side j := by
  rcases h with h | h | h
  · exact h
  · have hh : i.last < j.first := lt_of_not_ge (fun e => (h.2.2.1 e).1.not_ge he)
    exact Or.inr ⟨i.right.trans_lt hh,he,fun e => (hh.not_ge e).elim,h.2.2.2⟩
  · have hh : j.last < i.first := lt_of_not_ge (fun e => (h.2.2.1 e).1.not_ge he)
    exact Or.inl ⟨hh.trans_le i.left,he,fun e => (hh.not_ge e).elim,h.2.2.2⟩

theorem Side.diff (h : i.Side j) : i.time ≠ j.time :=
  h.elim (fun h => h.lt.ne') (fun h => h.lt.ne)

theorem OK.diff (h : i.OK j) : i.time ≠ j.time :=
  h.elim (fun h => h.diff) (fun h => h.diff.symm)

theorem OK.connected (h : i.OK j) (e : i.time+1 = j.time) : i.dst = j.src := by
  rcases h with (h|h) | (h|h)
  · have := h.lt; omega
  · exact h.2.2.2 e
  · exact h.2.2.2 e
  · have := h.lt; omega

theorem Side.clear (h : i.Side j) : ¬ j.Hits i.time :=
  fun m => h.elim (fun h => h.1.not_ge m.2) (fun h => h.1.not_ge m.1)

theorem Side.sep (h : i.Side j) (m : i.Meet j) : i.depth ≤ j.top :=
  h.elim (fun h => (h.2.2.1 m.1).2) (fun h => (h.2.2.1 m.2).2)

theorem OK.sep (h : i.OK j) (m : i.Meet j) : i.depth ≤ j.top ∨ j.depth ≤ i.top :=
  h.imp (fun h => h.sep m) (fun h => h.sep m.symm)

theorem OK.fits (h : i.OK j) (m : i.Hits j.time) : i.depth ≤ j.top :=
  (h.resolve_right (fun k => k.clear m)).sep ⟨m.1.trans j.right,j.left.trans m.2⟩

def separator {α : Type} [DecidableEq σ] (c : α → Arc σ) : Separator α where
  before i j := (c i).Before (c j)
  after i j := (c i).After (c j)
  ok i j := (c i).OK (c j)
  priority i := (c i).top
  beforeDec _ _ := inferInstance
  afterDec _ _ := inferInstance
  symm _ _ h := h.symm
  beforeTrans := Before.trans
  afterTrans := After.trans
  beforeClear := by
    intro i j h
    exact ⟨fun e => h.lt.ne (by rw [e]),Or.inl (Or.inl h)⟩
  afterClear := by
    intro i j h
    exact ⟨fun e => h.lt.ne (by rw [e]),Or.inl (Or.inr h)⟩
  apart := by
    intro i j k h g
    exact ⟨fun e => (h.lt.trans g.lt).ne (by rw [e]),apart h g⟩
  partition := partition

end Arc
end SAP.Quantitative.Path
