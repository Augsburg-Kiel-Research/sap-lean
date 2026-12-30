/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepScan

@[expose] public section

/-! Nearest-slot information at the two natural endpoints and at the two cuts suffices after arbitrary clipping. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

namespace Signal
variable {p : ℕ → Prop} {m t s l u : ℕ} {a b : Option ℕ}

def initial (l u : ℕ) (q : Reply) : Reply :=
  ⟨q.right.filter (· == l), q.right.filter fun x => decide (x ≤ u)⟩

def final (l u : ℕ) (q : Reply) : Reply :=
  ⟨q.left.filter fun x => decide (l ≤ x),q.left.filter (· == u)⟩

variable {q : Reply}

theorem left (h : Valid p m l q) (hl : l ≤ u) (hu : u < m) :
    (initial l u q).valid l u l p := by
  simp only [Reply.valid,initial,Option.mem_filter_iff,decide_eq_true_eq,beq_iff_eq]
  have ha := h.future
  refine ⟨?_,?_,?_,?_⟩
  · rintro i ⟨hi,rfl⟩
    exact ⟨le_rfl,le_rfl,(ha.1 i hi).2.2⟩
  · rintro i ⟨hi,hh⟩
    exact ⟨(ha.1 i hi).1,hh,(ha.1 i hi).2.2⟩
  · intro i he hi hp
    obtain rfl := le_antisymm he hi
    obtain ⟨j,hj,hji⟩ := ha.2 _ le_rfl (hl.trans_lt hu) hp
    exact ⟨j,⟨hj,le_antisymm hji (ha.1 _ hj).1⟩,(ha.1 _ hj).1⟩
  · intro i he hi hp
    obtain ⟨j,hj,hji⟩ := ha.2 i he (hi.trans_lt hu) hp
    exact ⟨j,⟨hj,hji.trans hi⟩,hji⟩

theorem right (h : Valid p m (u+1) q) :
    (final l u q).valid l u u p := by
  simp only [Reply.valid,final,Option.mem_filter_iff,decide_eq_true_eq,beq_iff_eq]
  have ha := h.past
  refine ⟨?_,?_,?_,?_⟩
  · rintro i ⟨hi,hh⟩
    exact ⟨hh,Nat.lt_succ_iff.mp (ha.1 i hi).1,(ha.1 i hi).2⟩
  · rintro i ⟨hi,rfl⟩
    exact ⟨le_rfl,le_rfl,(ha.1 i hi).2⟩
  · intro i hl he hp
    obtain ⟨j,hj,hij⟩ := ha.2 i (Nat.lt_succ_iff.mpr he) hp
    exact ⟨j,⟨hj,hl.trans hij⟩,hij⟩
  · intro i he hi hp
    obtain rfl := le_antisymm he hi
    obtain ⟨j,hj,hij⟩ := ha.2 _ (Nat.lt_succ_self _) hp
    have hu := Nat.lt_succ_iff.mp (ha.1 _ hj).1
    exact ⟨j,⟨hj,le_antisymm hu hij⟩,hu⟩

def near (p : ℕ → Prop) [DecidablePred p] (m t : ℕ) : Reply :=
  ⟨(scan p m (t+1)).left,(scan p m t).right⟩

theorem near_valid (p : ℕ → Prop) [DecidablePred p] (t : ℕ) (hu : u < m) :
    (restrict l u (near p m t)).valid l u t p :=
  clip (correct p m (t+1)).past (correct p m t).future hu

end Signal

end Scene
end SAP.Quantitative.Saturation
