/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceAverage

@[expose] public section

/-! A common dyadic transition works at both precisions. This lets the
same packing code serve the fine and coarse comparisons. -/
namespace SAP.Quantitative.Price
open Position (unit unit_add unit_pos unit_anti)
open Cutoff (e n σ)

def K : ℚ := 2^601
def margin : ℚ := unit 320
def stretch : ℚ := unit 921
def spread : ℚ := unit 156

theorem kp : 0 < K := by norm_num [K]
theorem kbig : 2 ≤ K := by
  exact (show (2:ℚ) = 2^1 by simp).le.trans (pow_le_pow_right₀ (by norm_num) (by decide))
theorem mp : 0 < margin := unit_pos _
theorem sp : 0 < stretch := unit_pos _
theorem tp : 0 < spread := unit_pos _
theorem msmall : 100*margin ≤ 1 := by
  have h : margin ≤ unit 7 := unit_anti (by decide)
  linarith only [h,show unit 7 = 1/128 by norm_num [unit]]
theorem tsmall : spread ≤ 1/4 :=
  (show spread ≤ unit 2 from unit_anti (by decide)).trans (by norm_num [unit])

theorem stretch_mul : stretch*K = margin := by
  rw [stretch,K,show 921 = 320+601 by rfl,unit_add,mul_assoc]
  simp [margin,unit,one_div,inv_pow]

theorem share_mul : fraction*(K:ℝ) = 2 := by
  rw [fraction,K,Rat.cast_pow,Rat.cast_ofNat,show 601 = 600+1 by rfl,pow_succ (2:ℝ) 600,
    ← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]

theorem loss_margin : 16*margin ≤ e*spread := by
  change 16*unit 320 ≤ _
  rw [show 320 = 4+316 by rfl,unit_add,← mul_assoc,show 16*unit 4 = 1 by norm_num [unit],
    one_mul,Position.e_unit,spread,← unit_add]
  exact unit_anti (by decide)

namespace Plan
variable (V : Plan)
theorem two : V.q < 2 := by linarith only [V.q_less,V.hi]
theorem small : V.v ≤ 2 := by unfold v; linarith only [V.sl,V.hi]

theorem depth : 4*spread ≤ V.step := by
  have h : (V.N:ℚ) ≤ (2:ℚ)^103 := by exact_mod_cast V.nmax
  rw [step,le_div_iff₀ V.np]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) tp.le)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left V.lo (by norm_num)))
  rw [spread,unit,one_div,inv_pow,show 156 = 53+103 by rfl,pow_add,mul_inv,← mul_assoc,
    mul_assoc (4*((2:ℚ)^53)⁻¹) _ _,inv_mul_cancel₀ (by positivity)]
  norm_num

theorem window : 1/V.v ≤ 1-2*spread := by
  rw [div_le_iff₀ V.vp]
  have h := mul_le_mul_of_nonneg_left V.small tp.le
  unfold v at h ⊢
  linarith only [h,V.depth]

theorem apart {k l : ℤ} (he : V.phase k = V.phase l) (hl : k < l) :
    4*K*V.scale k ≤ margin*V.scale l := by
  have h : (l-k)%(V.L:ℤ) = 0 := by
    rw [Int.sub_emod,← V.phase_eq k,← V.phase_eq l,he,sub_self,Int.zero_emod]
  have hm : k+V.L ≤ l := by
    by_contra! h'
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  have hm' := V.strict.monotone hm
  rw [V.add,show V.scale (V.L:ℤ) = V.v^V.L by rw [scale,zpow_natCast]] at hm'
  have hc : 4*K ≤ margin * 2^1024 := by
    rw [margin,K,unit,one_div,inv_pow,show 1024 = 320+704 by rfl,pow_add,← mul_assoc,
      inv_mul_cancel₀ (by positivity),one_mul,show (4:ℚ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  apply (mul_le_mul_of_nonneg_right hc (V.positive k).le).trans
  rw [mul_assoc,mul_comm ((2:ℚ)^1024)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left V.grow (V.positive k).le).trans hm') mp.le

end Plan

theorem band_fits {ι : Type} (X : Instance ι) (k : ℕ) (s : Finset ι) :
    4*K*(Cutoff.classes X k s).r ≤ Cutoff.side X k := by
  have h : 4*K*σ ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left Cutoff.sigma_bound (by linarith only [kp])).trans
    rw [K,← mul_div_assoc, mul_one,div_le_iff₀ (by positivity),one_mul,
      show (4:ℚ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  change 4*K*(σ*Cutoff.side X k) ≤ _
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Cutoff.side_pos _ _) h

end SAP.Quantitative.Price
