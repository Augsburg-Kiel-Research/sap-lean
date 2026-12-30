/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepClip
public import SAP.CellsSweepProbeSize

@[expose] public section

/-! Extend a floor trace across each exterior nonqualifying interval. The extension still carries its actual minimum as a lower bound. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

open Signal
def start (q : Reply) := q.left.elim 0 Nat.succ
def stop (m : ℕ) (q : Reply) := q.right.getD m
def firstSlot (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) :=
  start (scan (L.Qualifier T R j) m (T.first j))
def afterSlot (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) :=
  stop m (scan (L.Qualifier T R j) m (T.last j + 1))

theorem start_spec {p : ℕ → Prop} {q : Reply} (h : Valid p m t q) :
    start q ≤ t ∧ (0 < start q → p (start q - 1)) ∧
    ∀ x, start q ≤ x → x < t → ¬p x := by
  obtain ⟨hl,hu⟩ := h.past
  unfold start
  cases he : q.left with
  | none =>
    refine ⟨Nat.zero_le _,fun h => False.elim (Nat.lt_irrefl _ h),?_⟩
    intro x _ hx hp
    obtain ⟨j,hj,_⟩ := hu x hx hp
    rw [he] at hj
    contradiction
  | some i =>
    obtain ⟨hi,hp⟩ := hl i he
    refine ⟨hi,fun _ => hp,?_⟩
    intro x hh hx hp
    obtain ⟨j,hj,hij⟩ := hu x hx hp
    obtain rfl := Option.some.inj (he.symm.trans hj)
    exact not_lt_of_ge hij hh

theorem stop_spec {p : ℕ → Prop} {q : Reply} (ht : t ≤ m) (h : Valid p m t q) :
    t ≤ stop m q ∧ stop m q ≤ m ∧ (stop m q < m → p (stop m q)) ∧
    ∀ x, t ≤ x → x < stop m q → ¬p x := by
  obtain ⟨hl,hu⟩ := h.future
  unfold stop
  cases he : q.right with
  | none =>
    refine ⟨ht,le_rfl,fun h => False.elim (Nat.lt_irrefl _ h),?_⟩
    intro x hh hx hp
    obtain ⟨j,hj,_⟩ := hu x hh hx hp
    rw [he] at hj
    contradiction
  | some i =>
    obtain ⟨hi,he',hp⟩ := hl i he
    refine ⟨hi,he'.le,fun _ => hp,?_⟩
    intro x hh hx hp
    obtain ⟨j,hj,hij⟩ := hu x hh (hx.trans he') hp
    obtain rfl := Option.some.inj (he.symm.trans hj)
    exact not_lt_of_ge hij hx

def extended (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :=
  L.firstSlot T R j ≤ t ∧ t < L.afterSlot T R j

theorem extended_here (L : Scene ι) (R : ℚ) (h : Path.Sweep.Here T j t) :
    L.extended T R j t :=
  ⟨(start_spec (correct _ m (T.first j))).1.trans h.1,h.2.trans_lt
    (show T.last j < L.afterSlot T R j from (stop_spec
      (show T.last j+1 ≤ m from T.ends j) (correct _ _ _)).1)⟩

theorem extended.outside (h : L.extended T R j t) (hn : ¬Path.Sweep.Here T j t) :
    ¬L.Qualifier T R j t := by
  rcases lt_or_ge t (T.first j) with ht|ht
  · exact (start_spec (correct _ m (T.first j))).2.2 _ h.1 ht
  exact (stop_spec (show T.last j+1 ≤ m from T.ends j) (correct _ _ _)).2.2.2 _
    (lt_of_not_ge (fun e => hn ⟨ht,e⟩)) h.2

theorem extended.probe (h : L.extended T R j t) : L.probe T R j t := by
  rcases lt_or_ge t (T.first j) with ht|ht
  · refine .inr (.inr ⟨ht,?_⟩)
    intro x hx
    obtain ⟨hu,hl⟩ := mem_Ioo.mp hx
    exact (start_spec (correct _ m (T.first j))).2.2 _ (h.1.trans hu.le) hl
  rcases lt_or_ge (T.last j) t with hu|hu
  · refine .inr (.inl ⟨hu,?_⟩)
    intro x hx
    obtain ⟨hu,hl⟩ := mem_Ioo.mp hx
    exact (stop_spec (show T.last j+1 ≤ m from T.ends j) (correct _ _ _)).2.2.2 _
      hu (hl.trans h.2)
  exact .inl ⟨ht,hu⟩

theorem extended.least (h : L.Physical X R) (hr : 0 ≤ R) (hj : j ∈ L.F)
    (ht : L.extended T R j t) : L.u j ≤ L.slack T R t := by
  by_cases hh : Path.Sweep.Here T j t
  · exact FloorAt.least h ⟨hj,hh⟩
  have hn := ht.outside hh
  by_contra! h'
  have ha : ∃ A, L.TallAt T t A := by
    rcases least_cases T L R t (r X) with he|⟨A,ha,_⟩|⟨A,_,ha,_⟩
    · exact False.elim (by linarith only [h.thin hj,h.top hj,X.pos j,
        (show R < L.u j from he.symm.trans_lt h')])
    · exact ⟨A,ha⟩
    exact ⟨A,ha.1⟩
  exact hn ⟨ha,by linarith only [h',h.thin hj,(h.width_bounds T hr t).2,X.pos j]⟩

end Scene
end SAP.Quantitative.Saturation
