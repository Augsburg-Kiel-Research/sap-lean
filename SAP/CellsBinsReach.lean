/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsExplicit

@[expose] public section

/-! Remaining small names lie below a chosen partner whenever the pair slot is reached. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def Touch (i A : ι) := A ∈ Q.H ∧ Q.X.Meet i A
def Sees (i j : ι) := j ∈ Q.F ∧ Q.X.Meet i j
def Common (i A j : ι) := Q.Touch i A ∧ Q.Sees i j ∧ Q.Pair A j

variable {Q} {A i j : ι}
theorem elevated (hi : i ∈ Q.S) : 0 < Q.b i ∧ Q.b i ≤ Q.z i ∧ Q.z i ≤ 2*Q.b i := by
  have he := (propsS hi).2.2.2
  have hh : 2*Q.h i ≤ (2:ℝ)^1600*Q.h i :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by decide)) (Q.X.height_pos i).le
  exact ⟨by linarith only [hh.trans_lt he,Q.X.height_pos i],
    le_add_of_nonneg_right (Q.X.height_pos _).le,by linarith only [hh.trans_lt he]⟩

theorem limit_r (hi : i ∈ Q.S) : Q.z i ≤ Q.P.r :=
  (Q.hd.range i (propsS hi).2.1).trans
    (Rat.cast_le.mpr (Classes.room_bounds Q.hy (propsS hi).2.1).2)

theorem Touch.original (h : Q.Touch i A) (hi : i ∈ Q.S) :
    Q.z i ≤ clearance Q.X Q.y (Q.D i) A :=
  Q.hd.access i (propsS hi).2.1 A (mem_filter.mpr ⟨(propsH h.1).1,h.2⟩)

theorem Touch.total (h : Q.Touch i A) (hi : i ∈ Q.S) : Q.z i ≤ Q.r A :=
  (Q.hd.range _ (propsS hi).2.1).trans
    (Rat.cast_le.mpr (Q.P.minimum (mem_filter.mpr ⟨(propsH h.1).1,h.2⟩)))

theorem Touch.floor (h : Q.Touch i A) (hi : i ∈ Q.S) (ha : Q.D i = Q.a) :
    Q.z i ≤ Q.main A := by have := h.original hi; rwa [ha] at this

theorem Touch.ceiling (h : Q.Touch i A) (hi : i ∈ Q.S) (ha : Q.D i ≠ Q.a) :
    Q.z i ≤ Q.other A := by
  have e : Q.D i = !Q.a := by cases h : Q.D i <;> cases h' : Q.a <;> simp_all
  have := h.original hi
  rwa [e] at this

theorem Touch.painted (h : Q.Touch i A) (hi : i ∈ Q.S) (ha : Q.D i = Q.a)
    (hc : Q.c.painted (Q.b i)) : (1+1/2^37)*Q.b i < Q.r A :=
  outside_color Q.hd hi ha hc (mem_inter.mpr ⟨mem_filter.mpr ⟨(propsH h.1).1,h.2⟩,h.1⟩)

theorem Sees.separate (h : Q.Sees i j) (hi : i ∈ Q.S) (ha : Q.D i = Q.a) :
    Q.z i ≤ Q.b j ∨ Q.z j ≤ Q.b i := by
  have hn : i ≠ j := by
    rintro rfl
    exact (mem_filter.mp (propsS hi).1).2 (mem_filter.mp (propsF h.1).1).2
  have he := (inward_fits Q.hy Q.a).sep i (propsS hi).2.2.1 j (propsF h.1).2.2.1 hn h.2
  unfold z b
  rw [ha,(propsF h.1).2.2.2]
  exact he

theorem forbidden (hi : i ∈ Q.S) (ha : Q.D i = Q.a) (h : Q.Touch i A) (hj : j ∈ Q.F)
    (hl : Q.h j ≤ Q.b i) (hu : (1-fineδ)*Q.r A ≤ Q.h j) : False := by
  have h₀ := (elevated hi).1
  have h₁ := (elevated hi).2.1.trans (h.total hi)
  have hr := (propsH h.1).2.2.1
  unfold fineδ at hu
  have hh : Q.b i ≤ grid.q * Q.h j := by
    rw [grid_q]
    linarith only [h₁,hu,hr]
  have hc := colored hj (hl.trans (le_mul_of_one_le_left h₀.le grid.q1.le)) hh
  linarith only [h.painted hi ha hc,hl,hu,hr]

theorem Common.below (h : Q.Common i A j) (hi : i ∈ Q.S) (ha : Q.D i = Q.a) :
    Q.z i ≤ Q.b j :=
  (h.2.1.separate hi ha).resolve_right (fun hs =>
    forbidden hi ha h.1 h.2.1.1 ((le_add_of_nonneg_left (ranges h.2.1.1).1).trans hs) h.2.2.2)

theorem Common.total (h : Q.Common i A j) (hi : i ∈ Q.S) :
    Q.z i ≤ (Q.r A:ℝ) - Q.h j := by
  by_cases ha : Q.D i = Q.a
  · have hs := (h.below hi ha).trans (ranges h.2.1.1).2.1
    have hu := Rat.cast_le (K := ℝ) |>.mpr (pair_slack h.1.1 h.2.1.1 h.2.2)
    rw [Rat.cast_sub] at hu
    exact hs.trans hu
  · have hs := (h.1.ceiling hi ha).trans (v_lower h.1.1)
    have hu := Rat.cast_le (K := ℝ) |>.mpr (v_at h.2.1.1 h.2.2)
    rw [Rat.cast_sub] at hu
    exact hs.trans hu

end View
end
end SAP.Quantitative.Saturation
