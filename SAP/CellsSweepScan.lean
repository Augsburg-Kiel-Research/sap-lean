/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSignal

@[expose] public section

/-! The two cut registers update by the same rule in opposite directions and recover both nearest answers on any subinterval. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

namespace Signal
variable {p : ℕ → Prop} {m t s l u : ℕ} {a b : Option ℕ}

structure Valid (p : ℕ → Prop) (m t : ℕ) (q : Reply) : Prop where
  past : Before p t q.left
  future : After p m t q.right

variable {q q' : Reply}

theorem Valid.unique (h : Valid p m t q) (h' : Valid p m t q') : q = q' := by
  cases q
  cases q'
  exact congrArg₂ Reply.mk (h.past.unique h'.past) (h.future.unique h'.future)

def scan (p : ℕ → Prop) [DecidablePred p] (m t : ℕ) : Reply :=
  let v := (range t).filter p
  let w := (Ico t m).filter p
  ⟨if h : v.Nonempty then some (v.max' h) else none,
   if h : w.Nonempty then some (w.min' h) else none⟩

theorem correct (p : ℕ → Prop) [DecidablePred p] (m t : ℕ) : Valid p m t (scan p m t) := by
  let v := (range t).filter p
  let w := (Ico t m).filter p
  constructor
  · constructor
    · intro i hi
      change i ∈ (if h : v.Nonempty then some (v.max' h) else none) at hi
      split at hi
      next h =>
        obtain rfl := Option.mem_some_iff.mp hi
        have hh := mem_filter.mp (max'_mem _ h)
        exact ⟨mem_range.mp hh.1,hh.2⟩
      contradiction
    · intro i hi hp
      have hh : i ∈ v := mem_filter.mpr ⟨mem_range.mpr hi,hp⟩
      have hn : v.Nonempty := ⟨_,hh⟩
      exact ⟨v.max' hn,by simp [scan,show ((range t).filter p).Nonempty from hn,v],le_max' _ _ hh⟩
  constructor
  · intro i hi
    change i ∈ (if h : w.Nonempty then some (w.min' h) else none) at hi
    split at hi
    next h =>
      obtain rfl := Option.mem_some_iff.mp hi
      have hh := mem_filter.mp (min'_mem _ h)
      exact ⟨(mem_Ico.mp hh.1).1,(mem_Ico.mp hh.1).2,hh.2⟩
    contradiction
  intro i hi hu hp
  have hh : i ∈ w := mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hu⟩,hp⟩
  have hn : w.Nonempty := ⟨_,hh⟩
  exact ⟨w.min' hn,by simp [scan,show ((Ico t m).filter p).Nonempty from hn,w],min'_le _ _ hh⟩

def Joins (p : ℕ → Prop) [DecidablePred p] (t : ℕ) (q q' : Reply) :=
  q'.left = slide p t q.left ∧ q.right = slide p t q'.right

instance (p : ℕ → Prop) [DecidablePred p] (t : ℕ) (q q' : Reply) :
    Decidable (Joins p t q q') := by unfold Joins; infer_instance

theorem Valid.joins [DecidablePred p] (h : Valid p m t q) (h' : Valid p m (t+1) q')
    (ht : t < m) : Joins p t q q' :=
  ⟨h'.past.unique h.past.step,h.future.unique (h'.future.step ht)⟩

theorem Joins.eq [DecidablePred p] (h : Joins p t q q') (ht : ¬p t) : q = q' := by
  simp [Joins,slide,ht] at h
  cases q
  cases q'
  exact congrArg₂ Reply.mk h.1.symm h.2

def restrict (l u : ℕ) (q : Reply) : Reply :=
  ⟨q.left.filter fun x => decide (l ≤ x),q.right.filter fun x => decide (x ≤ u)⟩

theorem clip {e : ℕ} (h : Before p (e+1) a) (h' : After p m e b)
    (hu : u < m) : (restrict l u ⟨a,b⟩).valid l u e p := by
  simp only [Reply.valid,restrict,Option.mem_filter_iff,decide_eq_true_eq]
  refine ⟨?_,?_,?_,?_⟩
  · rintro i ⟨hi,hl⟩
    exact ⟨hl,Nat.lt_succ_iff.mp (h.1 i hi).1,(h.1 i hi).2⟩
  · rintro i ⟨hi,hh⟩
    exact ⟨(h'.1 i hi).1,hh,(h'.1 i hi).2.2⟩
  · intro i hl he hp
    obtain ⟨j,hj,hij⟩ := h.2 i (Nat.lt_succ_iff.mpr he) hp
    exact ⟨j,⟨hj,hl.trans hij⟩,hij⟩
  · intro i he hi hp
    obtain ⟨j,hj,hji⟩ := h'.2 i he (hi.trans_lt hu) hp
    exact ⟨j,⟨hj,hji.trans hi⟩,hji⟩

end Signal

end Scene
end SAP.Quantitative.Saturation
