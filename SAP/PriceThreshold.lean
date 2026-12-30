/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceOmission

@[expose] public section

/-! A single height threshold for all windows of a shift. -/
namespace SAP.Quantitative.Price
open Finset Position
open Cutoff (e n σ η)
def trials : ℕ := 2^210
def Z (t : ℕ) := unit (4000*t)
def width (t : ℕ) (p : ℚ) := unit 930 * (Z t*p)
def count (t : ℕ) := (2:ℕ)^(602+(930+4000*t))

theorem Zp (t : ℕ) : 0 < Z t := unit_pos _
theorem wd {p : ℚ} (t : ℕ) (h : 0 < p) : 0 < width t p :=
  mul_pos (unit_pos _) (mul_pos (Zp t) h)

theorem span (t : ℕ) (p : ℚ) : count t * width t p = 2*K*p := by
  rw [count,Nat.cast_pow,Nat.cast_ofNat,width,Z,← mul_assoc (unit 930),← unit_add,← mul_assoc,
    pow_add,unit,one_div,inv_pow,mul_assoc (2^602:ℚ),mul_inv_cancel₀ (by positivity),
    mul_one,K,show 602 = 1+601 by rfl,pow_add,pow_one]

theorem width_small (t : ℕ) {p : ℚ} (h : 0 < p) : width t p ≤ margin*p := by
  rw [width,← mul_assoc]
  have z : Z t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (unit_pos _).le z).trans (unit_anti (by decide))) h.le

theorem fits_body {t : ℕ} {p h : ℚ} (hp : 0 < p) (he : Z t*p ≤ h) :
    8*width t p ≤ stretch*h := by
  rw [width,← mul_assoc]
  have u : 8*unit 930 ≤ stretch := by
    rw [show 930 = 3+927 by rfl,unit_add,← mul_assoc,show 8*unit 3 = 1 by norm_num [unit],one_mul]
    exact unit_anti (by decide)
  exact mul_le_mul u he (mul_pos (Zp t) hp).le sp.le

theorem small_body (t : ℕ) {p : ℚ} (hp : 0 < p) :
    Z (t+1)*p ≤ Cells.delta η * width t p := by
  have he : unit 3070 ≤ Cells.delta η := by
    have hh := unit_anti (show 2000 ≤ 3070 by decide)
    have h : unit 2000 = 1/2^2000 := by rw [unit,one_div,inv_pow,one_div]
    rw [h] at hh
    have hd : 0 < Cells.delta η := Cells.delta_pos (by norm_num [η,e,n]) (by norm_num [η,e,n])
    exact (hh.trans Tiny.tiny_limit).trans (by
      linarith only [hd,mul_le_mul_of_nonneg_left (show e^3 ≤ 1 by norm_num [e,n]) hd.le])
  have h : Z (t+1) = unit 3070 * unit 930 * Z t := by
    rw [Z,Z,← unit_add,← unit_add,show 3070+930+4000*t = 4000*(t+1) by omega]
  rw [h,width,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (unit_pos _).le) (Zp _).le) hp.le

theorem threshold {t : ℕ} (ht : t ∈ range trials) : σ*K < Z t := by
  have h : σ ≤ unit (1+4000*t+601) := by
    apply unit_anti
    have := mem_range.mp ht
    unfold trials at this
    norm_num at this ⊢
    omega
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h kp.le)
  rw [unit_add,mul_assoc,K,show unit 601 * 2^601 = 1 by simp [unit,one_div,inv_pow],
    mul_one,unit_add,show unit 1 = 1/2 by norm_num [unit]]
  exact mul_lt_of_lt_one_left (Zp t) (by norm_num)

def Drop (p h : ℚ) (t : ℕ) := Z (t+1)*p ≤ h ∧ h < Z t*p
instance (p h : ℚ) (t : ℕ) : Decidable (Drop p h t) := by unfold Drop; infer_instance

theorem once {p h : ℚ} {t u : ℕ} (hp : 0 < p) (ht : Drop p h t) (hu : Drop p h u) : t = u := by
  have aux {a b : ℕ} (ha : Drop p h a) (hb : Drop p h b) : b ≤ a := by
    by_contra! h'
    exact hb.2.not_ge ((mul_le_mul_of_nonneg_right
      (unit_anti (Nat.mul_le_mul_left 4000 (show a+1 ≤ b by omega))) hp.le).trans ha.1)
  exact le_antisymm (aux hu ht) (aux ht hu)

end SAP.Quantitative.Price
