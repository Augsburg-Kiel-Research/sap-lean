/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionLoad

@[expose] public section

/-! Round the two endpoints of an explicit task to mesh cells strictly
inside the old task. The expansion pays for both rounding margins.
The image interval can therefore contain the full unscaled body. -/
namespace SAP.Position
open Quantitative.Cutoff (e n shortCutoff)
open Tiny (level)

variable (P : Plan)

def inRange (s : ℚ) (c : grid.Cell) := level s - 40005 ≤ c.1 ∧ c.1 ≤ level s

structure Encloses (s h : ℚ) (b : ℝ) (u v : grid.Cell) : Prop where
  lower : b ≤ grid.left u
  upper : (grid.right v:ℝ) ≤ (1-8*(grid.γ:ℝ))*(b+h)
  fit : h ≤ P.bend (grid.right v) - P.bend (grid.left u)
  first : inRange s u
  last : inRange s v

theorem shrink : 0 ≤ 1-8*(grid.γ:ℝ) := by
  have h : (grid.γ:ℝ) ≤ 1/32 := by simpa using Rat.cast_le (K := ℝ) |>.mpr grid.small
  linarith

theorem endpoint {s : ℚ} (hs : 0 < s) {x : ℝ}
    (hl : (grid.γ:ℝ)*s ≤ x) (hu : x ≤ s) :
    ∃ c, inRange s c ∧ x-8*grid.γ*s ≤ grid.left c ∧ (grid.right c:ℝ) ≤ x := by
  have he : grid.γ^2*s/16 ≤ grid.γ*s := by
    linarith only [mul_le_mul_of_nonneg_right grid.small (mul_pos grid.pos hs).le,
      mul_pos grid.pos hs]
  have hb : ((grid.γ^2*s/16:ℚ):ℝ) ≤ x := by
    have := Rat.cast_le (K := ℝ) |>.mpr he
    rw [Rat.cast_mul] at this
    exact this.trans hl
  obtain ⟨c,hc,hj⟩ := grid.normal_index hs hb hu
  obtain ⟨h,h'⟩ := hc.displacement hj
  exact ⟨c,distance _ hs hc,by
    linarith only [h,mul_le_mul_of_nonneg_left hu (Rat.cast_pos (K := ℝ) |>.mpr grid.pos).le],h'⟩

theorem enclose {s h p : ℚ} {b : ℝ} (hs : 0 < s) (hh : shortCutoff*s ≤ h)
    (hp : p ∈ P.scales) (hl : (P.α:ℝ)*p ≤ b) (hu : b+h ≤ 2*p) (ht : b+h ≤ s) :
    ∃ u v, Encloses P s h b u v := by
  let w := (grid.γ:ℝ)*s
  have he : 0 < w := mul_pos (Rat.cast_pos.mpr grid.pos) (Rat.cast_pos.mpr hs)
  have ha := mul_pos (Rat.cast_pos (K := ℝ) |>.mpr P.pos)
    (Rat.cast_pos (K := ℝ) |>.mpr (P.positive p hp))
  have hb := ha.le.trans hl
  have hm : 128*w ≤ (P.slope:ℝ)*h := by
    have hv : 128*grid.γ*s ≤ P.slope*h := (mul_le_mul_of_nonneg_right (mesh_margin (R := P.toRamp) P.large) hs.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh P.slope_pos.le)
    unfold w
    rw [← mul_assoc]
    exact_mod_cast hv
  have hd : (P.slope:ℝ) ≤ 1 := Rat.cast_le (K := ℝ) |>.mpr
      (P.slope_le.trans (by norm_num [e,n] : e ≤ 1)) |>.trans_eq (by simp)
  have hpos : (0:ℝ) < h := Rat.cast_pos.mpr ((mul_pos (unit_pos 3701) hs).trans_le hh)
  have hw : 128*w ≤ (h:ℝ) := hm.trans (mul_le_of_le_one_left hpos.le hd)
  obtain ⟨u,h₁,h₂,h₃⟩ := endpoint hs (x := b+16*w) (by change w ≤ _; linarith) (by linarith)
  obtain ⟨v,h₄,h₅,h₆⟩ := endpoint hs (x := b+h-16*w) (by change w ≤ _; linarith) (by linarith)
  have h₇ := Rat.cast_lt (K := ℝ) |>.mpr (Ramp.ordered u)
  have h₈ := Rat.cast_lt (K := ℝ) |>.mpr (Ramp.ordered v)
  have h₂' : b ≤ grid.left u := by unfold w at *; linarith only [h₂,he]
  have h₆' : (grid.right v:ℝ) ≤ (1-8*(grid.γ:ℝ))*(b+h) := by
    have hv := mul_le_mul_of_nonneg_left ht (Rat.cast_pos (K := ℝ) |>.mpr grid.pos).le
    unfold w at *
    linarith only [h₆,hv,he]
  have hw' : (h:ℝ)-40*w ≤ grid.right v - (grid.left u:ℝ) := by
    unfold w at *
    linarith only [h₅,h₃,h₇,h₈]
  have hh' : grid.left u ≤ grid.right v := by
    apply Rat.cast_le (K := ℝ) |>.mp
    linarith only [hw',hw,he]
  have hx : P.α*p/2 ≤ grid.left u := by
    apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    linarith only [ha,hl,h₂']
  have hy : grid.right v ≤ 2*p := by
    apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    linarith only [hu,h₆,he]
  refine ⟨u,v,h₂',h₆',?_,h₁,h₄⟩
  rw [P.expansion hp hx hh' hy]
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  have hz := Rat.cast_pos (K := ℝ) |>.mpr P.slope_pos
  linarith only [hw',hm,mul_le_mul_of_nonneg_right hd he.le,
    mul_le_mul_of_nonneg_left hw' hz.le,he]

end SAP.Position
