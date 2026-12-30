/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerInterior
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! # One-dimensional derivative estimates for the comparison function -/

namespace SAP.Lower
open Set
noncomputable section

theorem scalar_taylor (f g H : ℝ → ℝ)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt g (H s) s)
    {E : ℝ} (hE : 0 ≤ E) (hh : ∀ s ∈ Ioo (0:ℝ) 1, H 0 - E ≤ H s) :
    f 0 + g 0 + (1/2)*H 0 ≤ f 1 + E := by
  let R := fun t => f t - (H 0 / 2) * t^2
  have hr : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt R (g s - H 0*s) s := by
    intro s hs
    have he := (hf s hs).sub (((hasDerivAt_id' s).pow 2).const_mul (H 0/2))
    convert he using 1
    norm_num
    ring
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope R (fun t => g t - H 0*t)
    (show (0:ℝ) < 1 by norm_num) (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
    (fun t ht => hr t (Ioo_subset_Icc_self ht))
  have hsub : Icc (0:ℝ) s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hs.2.le
  obtain ⟨r,hrr,her⟩ := exists_hasDerivAt_eq_slope g H hs.1
    (fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg t (hsub (Ioo_subset_Icc_self ht)))
  have hb := hh r ⟨hrr.1,hrr.2.trans hs.2⟩
  have he' := (eq_div_iff (sub_pos.mpr hs.1).ne').mp her
  norm_num [R] at he
  linarith [mul_le_mul_of_nonneg_right hb hs.1.le,mul_le_mul_of_nonneg_left hs.2.le hE]

theorem supporting_line (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hg : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f (g s) s)
    (hm : MonotoneOn g (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    f x + g x*(y-x) ≤ f y := by
  rcases lt_trichotomy x y with h|h|h
  · have hs : Ioo x y ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hx.1.le hy.2
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g h
      (hf.mono (Icc_subset_Icc hx.1.le hy.2)) (fun s ht => hg s (hs ht))
    linarith [(eq_div_iff (sub_pos.mpr h).ne').mp he,
      mul_le_mul_of_nonneg_right (hm hx (hs hz) hz.1.le) (sub_pos.mpr h).le]
  · simp [h]
  · have hs : Ioo y x ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hy.1 hx.2.le
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g h
      (hf.mono (Icc_subset_Icc hy.1 hx.2.le)) (fun s ht => hg s (hs ht))
    linarith [(eq_div_iff (sub_pos.mpr h).ne').mp he,
      mul_le_mul_of_nonneg_right (hm (hs hz) hx hz.2.le) (sub_pos.mpr h).le]

end
end SAP.Lower
