/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerFourCompare

@[expose] public section

/-! # Choosing the noise, truncation degree and game thresholds -/

namespace SAP.Lower
open Cube
noncomputable section

theorem retention_bounds {s : ℕ} (hs : 0 < s) : 0 ≤ retention s ∧ retention s ≤ 1 := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  unfold retention
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hp (by positivity)),
    sub_le_self _ (by positivity)⟩

theorem retention_power {s : ℕ} (hs : 0 < s) (n : ℕ) :
    (n:ℝ)*retention s ^ n ≤ s := by
  obtain ⟨hl,hu⟩ := retention_bounds hs
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,←mul_assoc,add_mul,one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (add_le_add ih (pow_le_one₀ hl hu)) hl) ?_
    unfold retention
    field_simp
    linarith

theorem bounded_decay {s : ℕ} (hs : 0 < s) : Decay s 0 s := by
  intro n _
  obtain ⟨hl,hu⟩ := retention_bounds hs
  rw [sq,←mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl hu)).trans (retention_power hs n)

theorem tail_decay {s : ℕ} (hs : 0 < s) {H : ℝ} (hH : 0 < H) :
    ∃ h : ℕ, 0 < h ∧ Decay s (h+1) H := by
  obtain ⟨h,hh⟩ := exists_nat_gt ((s:ℝ)^2/H)
  have hp : (0:ℝ) < h := lt_trans (by positivity) hh
  refine ⟨h,by exact_mod_cast hp,?_⟩
  intro n hn
  have hhn : (h:ℝ) < n := by exact_mod_cast hn
  have he := (div_lt_iff₀ hH).mp (hh.trans hhn)
  have hl := (retention_bounds hs).1
  have ha := pow_le_pow_left₀ (by positivity) (retention_power hs n) 2
  exact (mul_le_mul_iff_right₀ (hp.trans hhn)).mp (by linarith)

theorem yes_parameters {ξ : ℚ} (hξ : 0 < ξ) :
    ∃ (s : ℕ) (α : ℚ), 0 < s ∧ 0 < α ∧ 2*α+1/(s:ℚ) ≤ ξ := by
  obtain ⟨s,hs⟩ := exists_nat_gt (2/ξ)
  have hp : (0:ℚ) < s := lt_trans (by positivity) hs
  refine ⟨s,ξ/4,by exact_mod_cast hp,by positivity,?_⟩
  have hh : 1/(s:ℚ) ≤ ξ/2 := by rw [div_le_iff₀ hp]; linarith [(div_lt_iff₀ hξ).mp hs]
  linarith

theorem no_parameters {ξ : ℝ} (hξ : 0 < ξ) {s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (H : ℝ) (h : ℕ) (β : ℝ), 0 < H ∧ 0 < h ∧ 0 < β ∧ Decay s (h+1) H ∧
      8*(ξ/8) + C*(4^h*((s:ℝ)*√(2*β*s))+H) ≤ 4*ξ := by
  let H := ξ/(1+C)
  have hH : 0 < H := by unfold H;positivity
  have hc : C*H ≤ ξ := by
    have := (div_eq_iff (by positivity : 1+C ≠ 0)).mp (show ξ/(1+C) = H from rfl)
    linarith
  obtain ⟨h,hh,ht⟩ := tail_decay hs hH
  let v := H/(4^h*(s:ℝ))
  have hv : 0 < v := by unfold v; positivity
  let β := v^2/(2*s)
  refine ⟨H,h,β,hH,hh,by unfold β;positivity,ht,?_⟩
  have he : 2*β*s = v^2 := by unfold β;field_simp
  have he' : 4^h*((s:ℝ)*v) = H := by unfold v;field_simp
  rw [he,Real.sqrt_sq hv.le,he']
  linarith

end
end SAP.Lower
