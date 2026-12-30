/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerKernels

@[expose] public section

/-! # The correlation integrals satisfy the radial derivative hypotheses -/

namespace SAP.Lower.Gaussian
open Box Primitive Set
noncomputable section

theorem integral_upper {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : Rad r)
    (hu : ∀ t, Rad t → f t ≤ 1/6) : integral f r ≤ (1/6)*r := by
  rw [←sub_zero (integral f r),←zero hf,difference hf hr.1]
  exact (csSup_le (nonempty hf 0 r) (fun _ hz =>
    upper hr.1 (1/6) (fun t ht => hu t ⟨ht.1,ht.2.trans hr.2⟩) hz)).trans (by simp)

theorem integral_nonneg {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ t, 0 ≤ f t) : 0 ≤ integral f r := by
  have he := scalar_compare _ _ (derivative hf) (fun t _ => hu t) r hr
  rwa [zero hf] at he

theorem f₂_nonneg (x r : ℝ) : 0 ≤ f₂ x r := by
  have := pi_pos
  unfold f₂ D
  positivity

theorem f₂_upper (x : ℝ) {r : ℝ} (hr : Rad r) : f₂ x r ≤ 1/6 := by
  have hpi : (314:ℝ)/100 ≤ pi := by
    have hh := normal.constant.1
    rw [piBox_numbers.1] at hh
    norm_num [scale] at hh
    linarith
  have hp : (96:ℝ)/100 ≤ √(1-r*r) := by
    have h : 0 ≤ 1-r*r := by nlinarith [hr.1,hr.2]
    nlinarith [Real.sq_sqrt h,Real.sqrt_nonneg (1-r*r),hr.1,hr.2]
  have hb : 6 ≤ 2*pi*√(1-r*r) := by nlinarith
  unfold f₂ D
  rw [radius_eq hr,div_le_iff₀ (by linarith)]
  have he : Real.exp (-(x*x/(1-r))) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (mul_self_nonneg _) (by linarith [hr.2])))
  linarith

theorem G₂_upper (x : ℝ) {r : ℝ} (hr : 0 ≤ r) : G₂ x r ≤ 1 := by
  have hn := integral_nonneg (f₂_cont_at x) hr (f₂_nonneg x)
  obtain ⟨hl,hu⟩ := cdf_bounds x
  unfold G₂
  nlinarith

theorem f₃_upper (x : ℝ) {r : ℝ} (hr : Rad r) : f₃ x r ≤ 1/6 :=
  (mul_le_of_le_one_right (f₂_nonneg x r) (cdf_bounds (arg x r)).2.le).trans (f₂_upper x hr)

theorem f₄_upper (x : ℝ) {r : ℝ} (hr : Rad r) : f₄ x r ≤ 1/6 := by
  have hc : 0 ≤ corr r := div_nonneg (small_bounds r).1 (by linarith [(small_bounds r).2])
  exact (mul_le_of_le_one_right (f₂_nonneg x r) (G₂_upper (arg x r) hc)).trans (f₂_upper x hr)

theorem half {x : ℝ} (hx : 0 ≤ x) : 1/2 ≤ Φ x := by
  have h0 : Φ 0 = 1/2 := by simp [Φ,cdf,normal.zero]
  rw [←h0]
  exact cdf_strict.monotone hx

theorem radial : Radial pi primitive G₂ G₃ G₄ where
  toNormal := normal
  start₂ v := by rw [G₂,zero (f₂_cont_at v),sub_zero];rfl
  start₃ v := by rw [G₃,zero (f₃_cont v),mul_zero,sub_zero];rfl
  start₄ v := by rw [G₄,zero (f₄_cont v),mul_zero,sub_zero];rfl
  pos₂ v r hv hr := by
    have hu := integral_upper (f₂_cont_at v) hr (fun _ h => f₂_upper v h)
    unfold G₂
    nlinarith [hr.2,half hv]
  pos₃ v r hv hr hsmall := by
    have hu := integral_upper (f₃_cont v) hr (fun _ h => f₃_upper v h)
    unfold G₃
    linarith [pow_le_pow_left₀ (by norm_num) (half hv) 3]
  pos₄ v r hz hr := by
    have hu := integral_upper (f₄_cont v) hr (fun _ h => f₄_upper v h)
    unfold G₄
    rw [show Φ v = 5/7 from hz]
    linarith [hr.2]
  le₃ v r hr := by
    have hu := integral_nonneg (f₃_cont v) hr.1
      (fun t => mul_nonneg (f₂_nonneg v t) (cdf_bounds _).1.le)
    unfold G₃
    linarith [pow_le_one₀ (cdf_bounds v).1.le (cdf_bounds v).2.le (n := 3)]
  d₂ v r hr := by
    refine (hasDerivAt_const r (Φ v ^ 2) |>.fun_sub (derivative (f₂_cont_at v) r)).congr_deriv ?_
    simp [f₂,radius_eq hr]
  d₃ v r hr := by
    refine (hasDerivAt_const r (Φ v ^ 3) |>.fun_sub
      ((derivative (f₃_cont v) r).const_mul 3)).congr_deriv ?_
    simp [f₃,f₂,arg,radius_eq hr,small_eq hr,Φ]
  d₄ v r hr := by
    refine (hasDerivAt_const r (Φ v ^ 4) |>.fun_sub
      ((derivative (f₄_cont v) r).const_mul 6)).congr_deriv ?_
    simp [f₄,f₂,arg,corr,radius_eq hr,small_eq hr]

end
end SAP.Lower.Gaussian
