/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceRoom

@[expose] public section

/-! A rational mesh for each price comparison. Four applications of
Bernoulli's bound give a doubling. The proof never expands the long period. -/
namespace SAP.Quantitative.Price

structure Plan where
  δ : ℚ
  N : ℕ
  L : ℕ
  lo : 1/2^39 ≤ δ
  hi : δ ≤ 1/2^10
  nmin : 100 ≤ N
  nmax : N ≤ 2^103
  period : N+1 < L
  block : L/4096*4096 = L
  large : (↑(L/4096):ℚ)*δ ≥ N/4

namespace Plan

def narrow : Plan := ⟨1/2^39,2^86,2^135,le_rfl,by norm_num,by decide,by decide,
  by decide,by decide,by norm_num⟩
def wide : Plan := ⟨1/2^10,2^103,2^125,by norm_num,le_rfl,by decide,le_rfl,
  by decide,by decide,by norm_num⟩
variable (V : Plan)

theorem precise : Precision (V.δ:ℝ) :=
  ⟨by simpa using Rat.cast_le (K := ℝ) |>.mpr V.lo,
    by simpa using Rat.cast_le (K := ℝ) |>.mpr V.hi⟩

theorem np : (0:ℚ) < V.N := by exact_mod_cast (show 0 < V.N by have := V.nmin; omega)
theorem dp : 0 < V.δ := lt_of_lt_of_le (by norm_num) V.lo
def step := 7/8 * V.δ / V.N
def v := 1+V.step
def q := V.v^V.N
def η := 1-1/V.v
def scale (k : ℤ) := V.v^k

theorem coeff : V.step*V.N = 7/8*V.δ := div_mul_cancel₀ _ V.np.ne'
theorem sp : 0 < V.step := div_pos (mul_pos (by norm_num) V.dp) V.np
theorem more : 1 < V.v := lt_add_of_pos_right _ V.sp
theorem vp : 0 < V.v := lt_trans zero_lt_one V.more
theorem qp : 0 < V.q := pow_pos V.vp _
theorem sl : V.step ≤ V.δ/100 := by
  have hn : (100:ℚ) ≤ V.N := by exact_mod_cast V.nmin
  linarith only [V.dp,V.coeff,mul_le_mul_of_nonneg_left hn V.sp.le]

theorem q_less : V.q < 1+91/100*V.δ := by
  have h : 0 < 1-V.step := by linarith only [V.sl,V.hi]
  have e : (1-V.step)*V.v ≤ 1 := by unfold v; nlinarith [sq_nonneg V.step]
  have hv := pow_le_pow_left₀ (mul_nonneg h.le V.vp.le) e V.N
  rw [mul_pow,one_pow] at hv
  have hb : 1-7/8*V.δ ≤ (1-V.step)^V.N := by
    have := one_add_mul_le_pow (a := - V.step) (by linarith only [h]) V.N
    rw [← sub_eq_add_neg] at this
    linarith only [this,V.coeff]
  have hf : (1-7/8*V.δ)*V.q ≤ 1 := (mul_le_mul_of_nonneg_right hb V.qp.le).trans hv
  have hk : 1 < (1-7/8*V.δ)*(1+91/100*V.δ) := by
    linarith only [V.dp,mul_le_mul_of_nonneg_left V.hi V.dp.le]
  exact lt_of_mul_lt_mul_left (hf.trans_lt hk) (by linarith only [V.hi])

theorem relative : (1-19/20*V.δ)*V.q ≤ 1/V.v := by
  rw [le_div_iff₀ V.vp]
  have h := mul_le_mul_of_nonneg_left V.q_less.le
    (by linarith only [V.hi] : 0 ≤ 1-19/20*V.δ)
  have he : (1-19/20*V.δ)*V.q ≤ 1-1/25*V.δ := by linarith only [h,sq_nonneg V.δ]
  apply le_trans (mul_le_mul_of_nonneg_right he V.vp.le)
  unfold v
  linarith only [V.dp,V.sl,mul_nonneg V.dp.le V.sp.le]

theorem grow : (2:ℚ)^1024 ≤ V.v^V.L := by
  have hl := (le_div_iff₀ V.np).mpr
    (show (7/32:ℚ)*V.N ≤ (↑(V.L/4096):ℚ)*(7/8*V.δ) by linarith only [V.large])
  rw [mul_div_assoc] at hl
  have h := one_add_mul_le_pow (a := V.step) (by linarith only [V.sp]) (V.L/4096)
  have he : 1+7/32 ≤ V.v^(V.L/4096) := (add_le_add_right hl _).trans h
  have h4 : 2 ≤ V.v^(V.L/4096*4) := by
    rw [pow_mul]
    exact (show (2:ℚ) ≤ (1+7/32)^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) he 4)
  have hL : V.L/4096*4*1024 = V.L := by rw [mul_assoc]; exact V.block
  have hh := pow_le_pow_left₀ (by norm_num) h4 1024
  rwa [← pow_mul,hL] at hh

end Plan
end SAP.Quantitative.Price
