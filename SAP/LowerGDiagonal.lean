/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGLine

@[expose] public section

/-! # Exact diagonal values of the distribution and its gradient -/

namespace SAP.Lower.Gaussian
open Box Primitive Set
noncomputable section

variable {S : Axes} {r : ℝ}

theorem line_rule {n : ℕ} (hs : S.card = n+2) (a : ℝ) (hr : 0 ≤ r)
    {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ)
    (he : ∀ t ∈ Icc 0 r, flux (C n) S (line a) t = b*f t) :
    C (n+2) S (line a) r = Φ a ^ (n+2) - b*integral f r := by
  have hd : Continuous (integral f) :=
    continuous_iff_continuousAt.mpr fun t => (derivative hf t).continuousAt
  have hh : integral (flux (C n) S (line a)) r = b*integral f r - b*integral f 0 :=
    on_segment (flux_cont_at n _ _) hr (continuous_const.mul hd)
      (fun t ht => ((derivative hf t).const_mul b).congr_deriv (he t (Ioo_subset_Icc_self ht)).symm)
  rw [C,product_line,hs,hh,zero hf,mul_zero,sub_zero]

theorem line_two (hs : S.card = 2) (a : ℝ) (hr : Rad r) :
    C 2 S (line a) r = G₂ a r := by
  rw [line_rule (n := 0) hs a hr.1 (f₂_cont_at a) 1,one_mul,G₂]
  intro t ht
  have hh : Rad t := ⟨ht.1,ht.2.trans hr.2⟩
  rw [flux_line 0 hs a hh 1 (by intro T hT;rw [C,product_line,hT,pow_zero])]
  norm_num

theorem line_three (hs : S.card = 3) (a : ℝ) (hr : Rad r) :
    C 3 S (line a) r = G₃ a r := by
  rw [line_rule (n := 1) hs a hr.1 (f₃_cont a) 3,G₃]
  intro t ht
  have hh : Rad t := ⟨ht.1,ht.2.trans hr.2⟩
  rw [flux_line 1 hs a hh (Φ (arg a t)) (by intro T hT;rw [C,product_line,hT,pow_one]),f₃]
  norm_num
  ring

theorem line_four (hs : S.card = 4) (a : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1/6) :
    C 4 S (line a) r = G₄ a r := by
  rw [line_rule (n := 2) hs a hr (f₄_cont a) 6,G₄]
  intro t ht
  have hh : Rad t := ⟨ht.1,by linarith [ht.2]⟩
  have hc : Rad (corr t) := by
    rw [corr,small_eq hh,R]
    have hp : 0 < 1-2*t := by linarith [ht.2]
    exact ⟨div_nonneg ht.1 hp.le,by rw [div_le_iff₀ hp];linarith [ht.2]⟩
  rw [flux_line 2 hs a hh (G₂ (arg a t) (corr t)) (fun T hT => line_two hT _ hc),f₄]
  norm_num
  ring

theorem cond_line (i : Idx) (a : ℝ) :
    cond i (line a) (1/6) = line (a*√(7/5)) := by
  have hσ := sigma_pos (1/6)
  have he : (1 + 1/6) / sigma (1/6) = √(7/5) := by
    rw [←Real.sqrt_sq (show 0 ≤ (1+1/6)/sigma (1/6) by positivity),div_pow,
      sigma_sq (by norm_num [Safe] : Safe 2 (1/6))]
    norm_num
  funext j
  unfold cond line
  rw [←he]
  ring

theorem step_sixth : step (1/6) = 1/5 := by norm_num [step]

theorem safe_four : Safe 4 (1/6) := by norm_num [Safe]

end
end SAP.Lower.Gaussian
