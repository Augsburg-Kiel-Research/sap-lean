/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerFourth

@[expose] public section

/-! # Hypercontractivity of low-degree biased Fourier polynomials -/

namespace SAP.Lower.Cube
open Function Finset
noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L]

theorem expect_cauchy (g f : Cube L → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : (expect fun y => g y ^ 2) ≤ a^2) (hf : (expect fun y => f y ^ 2) ≤ b^2) :
    (expect fun y => g y * f y) ≤ a*b := by
  have he : (expect fun y => g y * f y)^2 ≤ (a*b)^2 := by
    rw [mul_pow]
    refine le_trans (weighted_cauchy weight g f weight_nonneg) ?_
    exact mul_le_mul hg hf (sum_nonneg fun y _ => mul_nonneg (weight_nonneg y) (sq_nonneg _))
      (sq_nonneg _)
  nlinarith [mul_nonneg ha hb]

theorem expect_fourth (g f : Cube L → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : (expect fun y => g y ^ 4) ≤ a^2) (hf : (expect fun y => f y ^ 4) ≤ b^2) :
    (expect fun y => (g y ^ 2 + 4*f y ^ 2)^2) ≤ (a+4*b)^2 := by
  have he := expect_cauchy (fun y => g y ^ 2) (fun y => f y ^ 2) ha hb
    (by simpa only [←pow_mul] using hg) (by simpa only [←pow_mul] using hf)
  have he' : (expect fun y => (g y ^ 2 + 4*f y ^ 2)^2) =
      (expect fun y => g y ^ 4) + 8*(expect fun y => g y ^ 2 * f y ^ 2)
        + 16*(expect fun y => f y ^ 4) := by
    unfold expect
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith

theorem hypercontractive_support (S : Finset L) (c : Cube L → ℝ) (hc : Supported c S) :
    (expect fun y => poly c y ^ 4) ≤ charge c ^ 2 := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    let z : Cube L := fun _ => false
    have hz : ∀ a, a ≠ z → c a = 0 := by
      intro a hn
      by_contra he
      apply hn
      ext i
      exact Bool.eq_false_iff.mpr (fun hi => notMem_empty _ (hc a he i hi))
    have he : ∀ y, poly c y = c z := by
      intro y
      unfold poly
      rw [sum_eq_single z (fun a _ h => by rw [hz a h,zero_mul]) (by simp)]
      simp [z,character,basis]
    have hb : (expect fun y => poly c y ^ 2) ≤ charge c := by
      rw [poly_l2]
      exact sum_le_sum fun a _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
    simp only [he,expect_const] at hb ⊢
    exact (show c z ^ 4 = (c z ^ 2)^2 by ring).le.trans
      (pow_le_pow_left₀ (sq_nonneg _) hb _)
  | @insert i S _ ih =>
    rw [charge_split i,←expect_axis i]
    refine le_trans ?_ (expect_fourth _ _ (charge_nonneg _) (charge_nonneg _)
      (ih _ (part_supported false hc)) (ih _ (part_supported true hc)))
    exact expect_mono fun y => by rw [poly_split,poly_split i false]; exact bit_fourth _ _

theorem hypercontractive (c : Cube L → ℝ) (h : ℕ) (hc : ∀ a, c a ≠ 0 → degree a ≤ h) :
    (expect fun y => poly c y ^ 4) ≤ (4^h * (expect fun y => poly c y ^ 2))^2 :=
  (hypercontractive_support univ c (fun _ _ _ _ => mem_univ _)).trans
    (pow_le_pow_left₀ (charge_nonneg _) (charge_degree c h hc) _)

end
end SAP.Lower.Cube
