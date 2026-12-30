/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsPaint

@[expose] public section

/-! An increasing lower-endpoint map. Since a task uses a whole cell, a jump at an explicit height is harmless. Only the lower slope is needed for load. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool)
    (c : Choice)

def marksBelow (x : ℝ) := insert (0:ℝ)
  (((chosen P y D a c).filter fun j => P.X.height j ≤ x).image fun j => (P.X.height j:ℝ))

def top (x : ℝ) := (marksBelow P y D a c x).max' (insert_nonempty _ _)

def shape (x : ℝ) := max ((1-slope)*x)
  ((1-err)*x+(err+5*slope)*top P y D a c x)

def map (d : Bool) (x : ℝ) := if d = a then shape P y D a c x else (1-err)*x

variable {P y D a c} {x z : ℝ} {j : ι}

theorem top_spec : top P y D a c x = 0 ∨
    ∃ j ∈ chosen P y D a c, (P.X.height j:ℝ) ≤ x ∧ P.X.height j = top P y D a c x := by
  rcases mem_insert.mp (max'_mem (marksBelow P y D a c x) (insert_nonempty _ _)) with h|h
  · exact .inl h
  obtain ⟨j,hj,h⟩ := mem_image.mp h
  exact .inr ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,h⟩

theorem top_le (hx : 0 ≤ x) : top P y D a c x ≤ x := by
  rcases top_spec (P := P) (y := y) (D := D) (a := a) (c := c) (x := x) with h|⟨j,_,hj,h⟩
  · exact h.trans_le hx
  · exact h ▸ hj

theorem top_ge (hj : j ∈ chosen P y D a c) (hx : (P.X.height j:ℝ) ≤ x) :
    (P.X.height j:ℝ) ≤ top P y D a c x := by
  unfold top
  apply le_max'
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hx⟩,rfl⟩

theorem top_mono (h : x ≤ z) : top P y D a c x ≤ top P y D a c z := by
  rcases top_spec (P := P) (y := y) (D := D) (a := a) (c := c) (x := x) with he|⟨j,hj,hx,he⟩
  · exact he.trans_le (le_max' _ _ (mem_insert_self _ _))
  · exact he ▸ top_ge hj (hx.trans h)

theorem shape_lower (x : ℝ) : (1-slope)*x ≤ shape P y D a c x := le_max_left _ _

theorem shape_upper (hx : 0 ≤ x) : shape P y D a c x ≤ (1+5*slope)*x := by
  have hh := top_le (P := P) (y := y) (D := D) (a := a) (c := c) hx
  rw [shape,err_eq]
  apply max_le <;> unfold slope <;> linarith only [hx,hh]

theorem unpainted (hx : 0 ≤ x) (hu : ¬c.painted x) : shape P y D a c x = (1-slope)*x := by
  have ht : grid.q*top P y D a c x ≤ x := by
    rcases top_spec (P := P) (y := y) (D := D) (a := a) (c := c) (x := x) with h|⟨j,hj,he,h⟩
    · rw [h,mul_zero]; exact hx
    by_contra! h'
    rw [← h] at h'
    exact hu (colored hj (he.trans (le_mul_of_one_le_left hx grid.q1.le)) h'.le)
  apply max_eq_left
  rw [grid_q] at ht
  rw [err_eq]
  unfold slope
  linarith only [hx,ht]

theorem above (hj : j ∈ chosen P y D a c) (hx : (P.X.height j:ℝ) ≤ x) :
    (1+5*slope)*P.X.height j + (1-err)*(x-P.X.height j) ≤ shape P y D a c x := by
  apply le_trans _ (le_max_right _ _)
  rw [err_eq]
  unfold slope
  linarith only [top_ge hj hx]

theorem increase (d : Bool) (h : x ≤ z) :
    (1-err)*(z-x) ≤ map P y D a c d z - map P y D a c d x := by
  unfold map
  split
  · unfold shape
    have hh := top_mono (P := P) (y := y) (D := D) (a := a) (c := c) h
    rw [le_sub_iff_add_le,add_max]
    apply max_le
    · apply le_trans _ (le_max_left _ _)
      rw [err_eq]
      unfold slope
      linarith only [h]
    · apply le_trans _ (le_max_right _ _)
      rw [err_eq]
      unfold slope
      linarith only [hh]
  rw [mul_sub]

theorem floor_bounds (d : Bool) (hx : 0 ≤ x) :
    (1-err)*x ≤ map P y D a c d x ∧ map P y D a c d x ≤ (1+5*slope)*x := by
  unfold map
  split
  · exact ⟨le_trans (by rw [err_eq]; unfold slope; linarith only [hx]) (shape_lower _),
      shape_upper hx⟩
  exact ⟨le_rfl,by rw [err_eq]; unfold slope; linarith only [hx]⟩

end
end SAP.Quantitative.Saturation
