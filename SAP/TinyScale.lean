/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyLocate

@[expose] public section

namespace SAP.Tiny
open Quantitative.Cutoff Cells

set_option exponentiation.threshold 2048 in
theorem tiny_limit : (1:ℚ)/2^2000 ≤ delta η * e^3 / 64 := by
  rw [delta_eq]
  norm_num [η,e,n]

theorem tiny_threshold : σ ≤ delta η * e^3 / 64 := sigma_bound.trans tiny_limit

set_option exponentiation.threshold 512 in
theorem distance (s : ℚ) (hs : 0 < s) {b : ℝ} {c : trial.Cell}
    (loc : trial.Location s b c) :
    level s - 305 ≤ c.1 ∧ c.1 ≤ level s := by
  obtain ⟨hl,hu⟩ := bracket hs
  constructor
  · apply mono.le_iff_le.mp
    have he : pow2 (level s - 305) = pow2 (level s)*e^2/32 := by
      rw [pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0)]
      change pow2 (level s) / (2:ℚ)^(305:ℤ) = _
      rw [show (2:ℚ)^(305:ℤ) = 2^305 by norm_num]
      ring_nf
      norm_num [e,n]; ring
    rw [he]
    apply le_trans _ loc.scale
    change _ ≤ e^2*s/32
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg e)]
  · by_contra! h
    have := mono.monotone (show level s + 1 ≤ c.1 by omega)
    rw [succ] at this
    exact hu.not_ge (this.trans loc.bound)

namespace Grid
variable {G : Grid} {s : ℚ} {b : ℝ} {c : G.Cell}

theorem Location.width (loc : G.Location s b c) :
    G.γ^3*s/64 ≤ G.width c.1 := by
  have hw : G.step c.1 / 2 ≤ G.width c.1 := by
    unfold Grid.width
    linarith only [mul_le_mul_of_nonneg_right G.ratio_low (G.step_pos c.1).le]
  apply le_trans _ hw
  unfold step
  linarith only [mul_le_mul_of_nonneg_left loc.scale G.pos.le]

theorem Location.accessible (loc : G.Location s b c) {u : ℝ} {w : ℚ}
    (hb : b ≤ u) (hs : G.γ*s/2 ≤ w) (hu : (1-2*(G.γ:ℝ))*u ≤ w) : G.right c ≤ w := by
  rcases loc.access with h|h
  · have hl : (G.γ:ℝ) ≤ 1/32 := by simpa using Rat.cast_le (K := ℝ) |>.mpr G.small
    exact Rat.cast_le.mp (h.trans ((mul_le_mul_of_nonneg_left hb (by linarith)).trans hu))
  · exact h.trans hs

theorem Location.below (loc : G.Location s b c) (hb : b ≤ s) (hs : 0 ≤ s) :
    G.right c ≤ s := by
  apply loc.accessible hb
  · linarith only [mul_le_mul_of_nonneg_right G.small hs,hs]
  · linarith only [mul_nonneg (Rat.cast_nonneg (K := ℝ) |>.mpr G.pos.le)
      (Rat.cast_nonneg (K := ℝ) |>.mpr hs)]

end Grid

theorem small_at {τ s h : ℚ} {b : ℝ} {c : trial.Cell} (hs : 0 < s)
    (loc : trial.Location s b c) (hh : h ≤ τ*s)
    (ht : τ ≤ 1/2^2000) :
    h ≤ delta η * trial.width c.1 := by
  have hd : 0 < delta η := delta_pos (by norm_num [η,e,n]) (by norm_num [η,e,n])
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right (ht.trans tiny_limit) hs.le).trans
  change _ ≤ delta η * _
  have hw : e^3*s/64 ≤ trial.width c.1 := loc.width
  linarith only [mul_le_mul_of_nonneg_left hw hd.le]

theorem small {s h : ℚ} {b : ℝ} {c : trial.Cell} (hs : 0 < s)
    (loc : trial.Location s b c) (hh : h ≤ σ*s) :
    h ≤ delta η * trial.width c.1 :=
  small_at hs loc hh sigma_bound

end SAP.Tiny
