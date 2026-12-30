/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadFund

@[expose] public section

/-!
# An integer score for the wide-window dynamic program

Guess the largest comparison height. Using that height as the
unit numerator makes the rounded score at most quadratic in the
input size. The loss is charged just once per comparison task,
independently of the depth of the dissection.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset
variable {ι : Type} [Fintype ι] (X : Instance ι)

def mesh (j : ι) := X.height j / (128*(Fintype.card ι:ℚ))
def budget (ι : Type) [Fintype ι] := 16 * Fintype.card ι ^ 2
def coupon (j i : ι) := ⌊X.height i / (8*mesh X j)⌋₊

theorem mesh_pos (j : ι) : 0 < mesh X j := by
  let : Nonempty ι := ⟨j⟩
  have hh := Fintype.card_pos (α := ι)
  exact div_pos (X.pos j) (by positivity)

theorem coupon_upper (j i : ι) : 8*(coupon X j i * mesh X j) ≤ X.height i := by
  have hh := mul_pos (by norm_num : (0:ℚ) < 8) (mesh_pos X j)
  have he := Nat.floor_le (div_nonneg (X.pos i).le hh.le)
  rw [le_div_iff₀ hh] at he
  unfold coupon
  linarith only [he]

theorem coupon_lower (j i : ι) : X.height i ≤ 8*(coupon X j i * mesh X j + mesh X j) := by
  have hh := mul_pos (by norm_num : (0:ℚ) < 8) (mesh_pos X j)
  have he := Nat.lt_floor_add_one (X.height i / (8*mesh X j))
  rw [div_lt_iff₀ hh] at he
  unfold coupon
  linarith only [he]

theorem coupon_sum (s : Finset ι) (j : ι) :
    8*(s.sum (coupon X j) * mesh X j) ≤ s.sum X.height := by
  have hh := sum_le_sum (s := s) (fun i _ => coupon_upper X j i)
  rwa [← mul_sum,← sum_mul,← Nat.cast_sum] at hh

theorem coupon_total (s : Finset ι) (j : ι) (hj : j ∈ s) :
    s.sum X.height ≤ 9 * (s.sum (coupon X j) * mesh X j) := by
  have h₀ : X.height j ≤ s.sum X.height := single_le_sum (fun i _ => (X.pos i).le) hj
  have hh := sum_le_sum (s := s) (fun i _ => coupon_lower X j i)
  rw [← mul_sum,sum_add_distrib,← sum_mul,← Nat.cast_sum,sum_const,nsmul_eq_mul] at hh
  have hs := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (card_le_univ s)) (mesh_pos X j).le
  have hm : (Fintype.card ι:ℚ) * mesh X j = X.height j / 128 := by
    let : Nonempty ι := ⟨j⟩
    have hc : (0:ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    unfold mesh
    field_simp
  linarith only [h₀,hh,hs,hm,X.pos j]

theorem coupon_budget (s : Finset ι) (j : ι) (h : ∀ i ∈ s, X.height i ≤ X.height j) :
    s.sum (coupon X j) ≤ budget ι := by
  have he (i : ι) (hi : i ∈ s) : coupon X j i ≤ 16 * Fintype.card ι := by
    have hm : (128*Fintype.card ι:ℚ) * mesh X j = X.height j := by
      let : Nonempty ι := ⟨j⟩
      have hc : (0:ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      exact mul_div_cancel₀ _ (by positivity)
    apply Nat.cast_le (α := ℚ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_iff_left₀ (mesh_pos X j)).mp
      (by linarith only [hm,coupon_upper X j i,h i hi])
  have hh := sum_le_sum (s := s) he
  rw [sum_const,smul_eq_mul] at hh
  exact hh.trans ((Nat.mul_le_mul_right _ (card_le_univ s)).trans (by unfold budget; exact le_of_eq (by ring)))

end SAP.Quantitative.Trim.Broad
