/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGOrthant

@[expose] public section

/-! # The pair density and conditional arguments on the diagonal -/

namespace SAP.Lower.Gaussian
open Box Primitive Set
noncomputable section

def line (a : ℝ) : Quad := fun _ => a

variable {r : ℝ}

theorem safe_of_rad (h : Rad r) : Safe 2 r := ⟨h.1, by norm_num;linarith [h.2]⟩

theorem safe₃_of_rad (h : Rad r) : Safe (1+2) r := ⟨h.1, by norm_num;linarith [h.2]⟩

theorem step_step (h : Rad r) : step (step r) = corr r := by
  have hh := safe₃_of_rad h
  rw [step_eq hh.next,step_eq (safe_of_rad h),corr,small_eq h,R]
  have h₁ : 0 < 1-r := by linarith [h.2]
  have h₂ : 0 < 1-2*r := by linarith [h.2]
  have he : 0 < 1-r/(1-r) := sub_pos.mpr (by rw [div_lt_iff₀ h₁];linarith)
  field_simp
  ring

theorem pair_line (i j : Idx) (a : ℝ) (h : Rad r) :
    pair i j (line a) r = f₂ a r := by
  have hs := safe_of_rad h
  have hσ := sigma_pos r
  have h₁ : 0 < 1-r := by linarith [h.2]
  have he : -(a^2/2) + -(((a+r*a)/sigma r)^2/2) = -(a*a/(1-r)) := by
    rw [div_pow,sigma_sq hs]
    have h₂ : 0 < 1-r^2 := by rw [←sigma_sq hs];positivity
    field_simp
    ring
  have hq : √(1-r*r) = sigma r := by
    rw [←sq,←sigma_sq hs,Real.sqrt_sq hσ.le]
  unfold pair cond line φ bell f₂
  rw [div_mul_div_comm,←Real.exp_add,he,←sq (√(2*pi)),Real.sq_sqrt (mul_pos (by norm_num) pi_pos).le,
    div_div, radius_eq h,D,hq]

theorem conditional_factor (h : Rad r) :
    (1+2*step r)*factor r = √((1+r)/((1-r)*(1-2*r))) := by
  have h₂ := safe_of_rad h
  have h₃ := (safe₃_of_rad h).next
  have h₁ : 0 < 1-r := by linarith [h.2]
  have hp : 0 < 1-2*r := by linarith [h.2]
  have ht := sigma_pos r
  have hu := sigma_pos (step r)
  have he : 0 ≤ (1+2*step r)*factor r := by
    have := h₃.1
    unfold factor
    positivity
  rw [←Real.sqrt_sq he]
  congr 1
  unfold factor
  rw [mul_pow,inv_pow,mul_pow,sigma_sq h₂,sigma_sq h₃]
  have hq : 0 < 1-r^2 := by rw [←sigma_sq h₂];positivity
  have ha : 0 < 1-(step r)^2 := by rw [←sigma_sq h₃];positivity
  rw [step_eq h₂] at ha ⊢
  rw [←div_eq_mul_inv,div_eq_div_iff (mul_pos hq ha).ne' (mul_pos h₁ hp).ne']
  field_simp
  ring

theorem cond₂_line (i j : Idx) (a : ℝ) (h : Rad r) :
    cond₂ i j (line a) r = line (arg a r) := by
  funext k
  rw [cond₂_eq i j k _ (safe_of_rad h)]
  unfold line arg
  rw [small_eq h,B,←conditional_factor h]
  ring

theorem product_line (S : Axes) (a : ℝ) : product S (line a) = Φ a ^ S.card := by
  simp [product,line]

theorem flux_line (n : ℕ) {S : Axes} (hs : S.card = n+2) (a : ℝ) (h : Rad r) (b : ℝ)
    (he : ∀ T : Axes, T.card = n → C n T (line (arg a r)) (corr r) = b) :
    flux (C n) S (line a) r = (n+2 : ℝ)*(n+1)*(f₂ a r * b)/2 := by
  unfold flux pairs
  have hh : ∀ i ∈ S, (∑ j ∈ S.erase i, two (C n) S (line a) r i j) =
      (n+1 : ℝ)*(f₂ a r * b) := by
    intro i hi
    have hc : (S.erase i).card = n+1 := by rw [Finset.card_erase_of_mem hi,hs];omega
    rw [Finset.sum_congr (s₂ := S.erase i) (g := fun _ => f₂ a r * b) rfl (by
      intro j hj
      rw [two,pair_line i j a h,cond₂_line i j a h,step_step h,he _ (by
        rw [Finset.card_erase_of_mem hj,hc];omega)]),Finset.sum_const,hc,nsmul_eq_mul]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hh,Finset.sum_const,hs,nsmul_eq_mul]
  push_cast
  ring

end
end SAP.Lower.Gaussian
