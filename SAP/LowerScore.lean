/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPolar
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-! # The standard normal distribution covers the open unit interval -/

namespace SAP.Lower.Gaussian
open Box Primitive Set Filter Topology
noncomputable section

theorem primitive_odd (x : ℝ) : primitive (-x) = -primitive x := by
  have he : ∀ t, HasDerivAt (fun y => -primitive (-y)) (bell t) t := by
    intro t
    exact ((derivative bell_cont (-t)).comp t (hasDerivAt_id' t).neg).neg.congr_deriv
      (by simp [bell])
  have hh := unique bell_cont _ he x
  change primitive x = -primitive (-x) - -primitive (-0) at hh
  rw [neg_zero,show primitive 0 = 0 from normal.zero] at hh
  linarith

theorem cdf_symm (x : ℝ) : Φ (-x) = 1 - Φ x := by
  unfold Φ cdf
  rw [primitive_odd]
  ring

theorem primitive_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ primitive x := by
  have he := scalar_compare primitive bell (derivative bell_cont) (fun _ _ => (Real.exp_pos _).le) x hx
  rwa [show primitive 0 = 0 from normal.zero] at he

theorem corner_limit : Tendsto corner atTop (𝓝 0) := by
  have he : Tendsto bell atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num : (0:ℝ) < 2)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun x => (corner_bound x).1) (fun x => (corner_bound x).2)

theorem primitive_limit : Tendsto primitive atTop (𝓝 (√(2*pi)/2)) := by
  have he : Tendsto (fun x => 2*pi - 8*corner x) atTop (𝓝 (2*pi)) := by
    simpa using (tendsto_const_nhds (x := 2*pi)).sub (corner_limit.const_mul 8)
  have hh := (Real.continuous_sqrt.tendsto _ |>.comp he).div_const 2
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hs : 2*pi - 8*corner x = (2*primitive x)^2 := by linarith [corner_identity x]
  simp only [Function.comp_apply,hs,Real.sqrt_sq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (primitive_nonneg hx))]
  ring

theorem cdf_limit : Tendsto Φ atTop (𝓝 1) := by
  have hp := pi_pos
  have h : (1:ℝ)/2 + (√(2*pi)/2)/√(2*pi) = 1 := by field_simp;ring
  rw [← h]
  exact tendsto_const_nhds.add (primitive_limit.div_const _)

theorem cdf_bounds (x : ℝ) : 0 < Φ x ∧ Φ x < 1 := by
  have hh : ∀ y, Φ y < 1 := by
    intro y
    have he := cdf_strict (show y < y+1 by linarith)
    exact he.trans_le (ge_of_tendsto cdf_limit
      ((eventually_ge_atTop (y+1)).mono fun _ h => cdf_strict.monotone h))
  exact ⟨by linarith [hh (-x),cdf_symm x],hh x⟩

theorem onto {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ∃ x, Φ x = s := by
  obtain ⟨x,hx,hx',hx''⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((cdf_limit.eventually (eventually_gt_nhds hs.2)).and
     (cdf_limit.eventually (eventually_gt_nhds (show 1-s < 1 by linarith [hs.1]))))).exists
  obtain ⟨y,_,he⟩ := intermediate_value_Icc (show -x ≤ x by linarith) cdf_cont.continuousOn
    (show s ∈ Icc (Φ (-x)) (Φ x) from ⟨by rw [cdf_symm];linarith,hx'.le⟩)
  exact ⟨y,he⟩

def score (s : ℝ) := if h : s ∈ Ioo (0:ℝ) 1 then Classical.choose (onto h) else 0

theorem cdf_score {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : Φ (score s) = s := by
  rw [score,dite_eq_left hs]
  exact Classical.choose_spec (onto hs)

theorem score_cdf (x : ℝ) : score (Φ x) = x := cdf_strict.injective (cdf_score (cdf_bounds x))

theorem score_at_t : score t = z := by simpa [quantile_eq,t] using score_cdf z

theorem score_deriv {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt score (φ (score s))⁻¹ s := by
  have he : ∀ᶠ u in 𝓝 s, Φ (score u) = u :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hs.1 hs.2)).mono fun _ h => cdf_score h
  have hc : ContinuousAt score s := by
    rw [ContinuousAt,tendsto_order]
    constructor
    · intro a ha
      have hh := cdf_strict ha
      rw [cdf_score hs] at hh
      filter_upwards [he,eventually_gt_nhds hh] with y hy h
      exact cdf_strict.lt_iff_lt.mp (hy.symm ▸ h)
    · intro a ha
      have hh := cdf_strict ha
      rw [cdf_score hs] at hh
      filter_upwards [he,eventually_lt_nhds hh] with y hy h
      exact cdf_strict.lt_iff_lt.mp (by rw [hy];exact h)
  exact HasDerivAt.of_local_left_inverse hc (cdf_deriv _) (phi_pos _).ne' he

end
end SAP.Lower.Gaussian
