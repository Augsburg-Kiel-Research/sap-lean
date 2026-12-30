/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Rounding coins for the cell game

The forward moment controls the failure probability of a fixed
comparison. The inverse moment is normalized to mean one. Its lower
bound holds for every sequence of tosses, including adaptive plays.
Only the analysis uses logarithms. All decisions use rationals.
-/

namespace SAP.Cells.Coin
open Finset

def frac (z : ℚ) := z - ⌊z⌋₊

def tokens (z : ℚ) (b : Bool) : ℕ := if b then ⌊z⌋₊+1 else ⌊z⌋₊

def prob (z : ℚ) (b : Bool) : ℚ := if b then frac z else 1-frac z

def mean (z : ℚ) (g : Bool → ℚ) := prob z true * g true + prob z false * g false

def bonus (η z : ℚ) (b : Bool) : ℚ := (1+η)^tokens z b

/-- After canceling the common power of the base, the inverse moment
multiplier only depends on the fractional part and the bit. -/
def factor (η z : ℚ) (b : Bool) : ℚ :=
  (if b then 1 else 1+η) / (1 + (1-frac z)*η)

variable {η z : ℚ}

theorem frac_nonneg (hz : 0 ≤ z) : 0 ≤ frac z := sub_nonneg.mpr (Nat.floor_le hz)

theorem frac_lt (z : ℚ) : frac z < 1 := by unfold frac; linarith [Nat.lt_floor_add_one z]

theorem prob_nonneg (hz : 0 ≤ z) (b : Bool) : 0 ≤ prob z b := by
  cases b
  · exact sub_nonneg.mpr (frac_lt z).le
  · exact frac_nonneg hz

theorem prob_total (z : ℚ) : prob z true + prob z false = 1 := by simp [prob]

theorem mean_tokens (z : ℚ) : mean z (fun b => tokens z b) = z := by
  simp [mean,tokens,prob,frac]
  ring

theorem denom_pos (hη : 0 < η) (z : ℚ) : 0 < 1 + (1-frac z)*η :=
  add_pos zero_lt_one (mul_pos (sub_pos.mpr (frac_lt z)) hη)

theorem factor_pos (hη : 0 < η) (z : ℚ) (b : Bool) : 0 < factor η z b := by
  apply div_pos _ (denom_pos hη z)
  split <;> positivity

theorem mean_factor (hη : 0 < η) (z : ℚ) : mean z (factor η z) = 1 := by
  simp only [mean,prob,factor,ite_true,Bool.false_eq_true,ite_false]
  have h := (denom_pos hη z).ne'
  field_simp
  ring

theorem mean_bonus (η z : ℚ) : mean z (bonus η z) =
    (1+η)^⌊z⌋₊ * (1+η*frac z) := by
  simp [mean,bonus,prob,tokens,pow_succ]
  ring

theorem mean_bonus_bound (hη : 0 < η) (hz : 0 ≤ z) :
    (mean z (bonus η z) : ℝ) ≤ Real.exp (η*z) := by
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have hf : (0 : ℝ) ≤ frac z := by exact_mod_cast frac_nonneg hz
  have hz' : (z : ℝ) = ⌊z⌋₊ + (frac z : ℝ) := by simp [frac]
  rw [mean_bonus]
  push_cast
  rw [hz',mul_add (η:ℝ) (⌊z⌋₊:ℝ),mul_comm (η:ℝ) (⌊z⌋₊:ℝ),Real.exp_add,Real.exp_natCast_mul]
  have hp (x : ℝ) : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hp _) _) (hp _)
    (by positivity) (by positivity)

theorem log_base_lower (e : ℝ) (he : 0 < e) :
    e - e^2/2 ≤ Real.log (1+e) := by
  apply le_trans _ (Real.le_log_one_add_of_nonneg he.le)
  rw [le_div_iff₀ (by positivity : 0 < e+2)]
  linarith [pow_pos he 3]

theorem log_factor (hη : 0 < η) (hz : 0 ≤ z) (b : Bool) :
    (η:ℝ) * (1-η) * z - η * tokens z b ≤ Real.log (factor η z b) := by
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have hf : (0 : ℝ) ≤ frac z := by exact_mod_cast frac_nonneg hz
  have hD : (0 : ℝ) < 1 + (1 - (frac z : ℝ)) * η := by exact_mod_cast denom_pos hη z
  have hs : (z : ℝ) = ⌊z⌋₊ + (frac z : ℝ) := by simp [frac]
  have hk : 0 ≤ (η:ℝ)^2 * ⌊z⌋₊ := by positivity
  cases b with
  | false =>
    have h := Real.one_sub_inv_le_log_of_pos
      (div_pos (by positivity : (0:ℝ) < 1+η) hD)
    rw [inv_div] at h
    simp only [factor,tokens,Bool.false_eq_true,ite_false]
    push_cast
    apply le_trans _ h
    rw [le_sub_comm,div_le_iff₀ (by positivity : (0:ℝ) < 1+η),hs]
    linarith [mul_nonneg hk he.le,mul_nonneg (pow_pos he 3).le hf]
  | true =>
    have h := Real.log_le_sub_one_of_pos hD
    simp only [factor,tokens,ite_true]
    push_cast
    rw [one_div,Real.log_inv,hs]
    linarith [mul_nonneg (sq_nonneg (η:ℝ)) hf]

variable {ι : Type} (s : Finset ι) (zs : ι → ℚ) (bits : ι → Bool) (η : ℚ)

def count : ℕ := ∑ i ∈ s, tokens (zs i) (bits i)
def potential : ℚ := ∏ i ∈ s, factor η (zs i) (bits i)

variable {η}

theorem potential_pos (hη : 0 < η) : 0 < potential s zs bits η :=
  prod_pos fun i _ => factor_pos hη (zs i) (bits i)

theorem log_potential (hη : 0 < η) (hz : ∀ i ∈ s, 0 ≤ zs i) :
    (η:ℝ)*(1-η)*(∑ i ∈ s, (zs i : ℝ)) - η * count s zs bits ≤
      Real.log (potential s zs bits η) := by
  have hn (i : ι) (_ : i ∈ s) : (factor η (zs i) (bits i) : ℝ) ≠ 0 :=
    (show (0:ℝ) < factor η (zs i) (bits i) by exact_mod_cast factor_pos hη _ _).ne'
  rw [potential,Rat.cast_prod,Real.log_prod hn,count,Nat.cast_sum,
    mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i hi => log_factor hη (hz i hi) (bits i)

/-- The token test and the product together certify the true load,
even if the list of accepted tasks was chosen adaptively. -/
theorem overload {L : ℚ} (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L)
    (hz : ∀ i ∈ s, 0 ≤ zs i)
    (hc : (count s zs bits : ℚ) ≤ (1-4*η)*L)
    (ho : (1-2*η)*L ≤ ∑ i ∈ s, zs i) :
    Real.exp ((η:ℝ)^2*L) ≤ (potential s zs bits η : ℝ) := by
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have he' : (η : ℝ) ≤ 1 := by exact_mod_cast (show η ≤ 1 by linarith)
  have hl : (0:ℝ) ≤ L := by exact_mod_cast hL
  have hc' : (count s zs bits : ℝ) ≤ (1-4*(η:ℝ))*L := by exact_mod_cast hc
  have ho' : (1-2*(η:ℝ))*L ≤ ∑ i ∈ s, (zs i : ℝ) := by exact_mod_cast ho
  have hp : (0 : ℝ) < potential s zs bits η := by exact_mod_cast potential_pos s zs bits hη
  apply (Real.le_log_iff_exp_le hp).mp
  apply le_trans _ (log_potential s zs bits hη hz)
  have he'' : 0 ≤ (η:ℝ)*(1-η) := mul_nonneg he.le (by linarith)
  linarith [mul_le_mul_of_nonneg_left hc' he.le, mul_le_mul_of_nonneg_left ho' he'',
    mul_nonneg (pow_pos he 3).le hl]

def law (hz : ∀ i, 0 ≤ zs i) : Choices ι Bool where
  p i := prob (zs i)
  nonneg i := prob_nonneg (hz i)
  total i := by rw [Fintype.sum_bool]; exact prob_total _

variable [DecidableEq ι] [Fintype ι]

theorem independent (hz : ∀ i, 0 ≤ zs i) (g : ι → Bool → ℚ) :
    (law zs hz).avg (fun f => ∏ i ∈ s, g i (f i)) = ∏ i ∈ s, mean (zs i) (g i) := by
  let q := fun i b => prob (zs i) b * (if i ∈ s then g i b else 1)
  have h (f : ι → Bool) :
      (law zs hz).mass f * ∏ i ∈ s, g i (f i) = ∏ i, q i (f i) := by
    simp only [q,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter]
    rfl
  have he (i : ι) : ∑ b, q i b = if i ∈ s then mean (zs i) (g i) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ s <;> simp [q,hi,mean,prob_total]
  unfold Choices.avg
  simp only [h,← Fintype.prod_sum (κ := fun _ => Bool) q,he,
    ← prod_filter,filter_mem_eq_inter,univ_inter]

theorem mgf (hη : 0 < η) (hz : ∀ i, 0 ≤ zs i) :
    ((law zs hz).avg (fun f => (1+η)^count s zs f) : ℝ) ≤
      Real.exp ((η:ℝ) * ∑ i ∈ s, (zs i : ℝ)) := by
  have h (f : ι → Bool) : (1+η)^count s zs f = ∏ i ∈ s, bonus η (zs i) (f i) :=
    (prod_pow_eq_pow_sum s (fun i => tokens (zs i) (f i)) (1+η)).symm
  simp only [h]
  rw [independent s zs hz (fun i => bonus η (zs i)),Rat.cast_prod,mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ (fun i _ => mean_bonus_bound hη (hz i))
  intro i _
  rw [mean_bonus]
  have hfi := frac_nonneg (hz i)
  positivity

def excess (L η : ℚ) (f : ι → Bool) : ℚ :=
  if (1-5*η)*L < (count s zs f : ℚ) then 1 else 0

omit [DecidableEq ι] [Fintype ι] in
theorem excess_mgf {L : ℚ} (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L)
    (f : ι → Bool) :
    (excess s zs L η f : ℝ) * Real.exp (((η:ℝ)-η^2/2)*((1-5*η)*L)) ≤
      ((1+η:ℚ)^count s zs f : ℚ) := by
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have he' : (η : ℝ) ≤ 1 := by exact_mod_cast (show η ≤ 1 by linarith)
  have hl : (0 : ℝ) ≤ (1-5*(η:ℝ))*L := by
    exact_mod_cast (mul_nonneg (by linarith : 0 ≤ 1-5*η) hL)
  unfold excess
  split
  · rename_i h
    have hc : (1-5*(η:ℝ))*L ≤ count s zs f := by exact_mod_cast h.le
    push_cast
    rw [one_mul,← Real.le_log_iff_exp_le (by positivity),Real.log_pow,mul_comm (count s zs f:ℝ)]
    exact mul_le_mul (log_base_lower η he) hc hl (Real.log_nonneg (by linarith))
  · push_cast
    rw [zero_mul]
    positivity

theorem upper_tail {L : ℚ} (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L)
    (hz : ∀ i, 0 ≤ zs i) (hs : ∑ i ∈ s, zs i ≤ (1-6*η)*L) :
    ((law zs hz).avg (excess s zs L η) : ℝ) ≤ Real.exp (-(η:ℝ)^2*L/2) := by
  let A := ((η:ℝ)-η^2/2)*((1-5*η)*L)
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have hl : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have hs' : ∑ i ∈ s, (zs i : ℝ) ≤ (1-6*(η:ℝ))*L := by exact_mod_cast hs
  apply (mul_le_mul_iff_left₀ (Real.exp_pos A)).mp
  apply le_trans _ ((mgf s zs hη hz).trans ?_)
  · simp only [Choices.avg,Rat.cast_sum,Rat.cast_mul,sum_mul,mul_assoc]
    apply sum_le_sum
    intro f _
    exact mul_le_mul_of_nonneg_left (excess_mgf s zs hη h1 hL f)
      (by exact_mod_cast (law zs hz).mass_nonneg f)
  · rw [← Real.exp_add,Real.exp_le_exp]
    unfold A
    linarith [mul_le_mul_of_nonneg_left hs' he.le, mul_nonneg (pow_pos he 3).le hl]

end SAP.Cells.Coin
