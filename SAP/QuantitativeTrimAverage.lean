/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrim

@[expose] public section

/-!
# Averaging the local trimming over shifts

One average per scale avoids assigning a body to a particular cut.
Every body is sampled with total mass at least a half. Retain the
bodies that survive trimming with mass at least a quarter.
-/
noncomputable section
namespace SAP.Quantitative.Trim
open Finset Rows Shifts
variable {ι : Type}

def avg (g : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range 29, (∑ p ∈ range (2*2^j), g j p) / ((2*2^j:ℕ):ℝ)

theorem avg_mono {g h : ℕ → ℕ → ℝ} (hh : ∀ j p, g j p ≤ h j p) : avg g ≤ avg h :=
  sum_le_sum fun _ _ => div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hh _ _)
    (Nat.cast_nonneg _)

theorem avg_const (c : ℝ) : avg (fun _ _ => c) = 29*c := by
  unfold avg
  have he (j : ℕ) : (∑ _p ∈ range (2*2^j), c) / ((2*2^j:ℕ):ℝ) = c := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  simp only [he]
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem avg_sub (g h : ℕ → ℕ → ℝ) :
    avg g - avg h = avg (fun j p => g j p - h j p) := by
  simp only [avg,sum_sub_distrib,sub_div]

variable [DecidableEq ι]

def mass (v : ℕ → ℕ → Finset ι) (i : ι) :=
  avg fun j p => if i ∈ v j p then 1 else 0

theorem mass_nonneg (v : ℕ → ℕ → Finset ι) (i : ι) : 0 ≤ mass v i := by
  unfold mass avg
  exact sum_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun _ _ => by dsimp; split <;> norm_num) (Nat.cast_nonneg _)

theorem mass_sum (v : ℕ → ℕ → Finset ι) (u : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ u, mass v i * w i) =
      avg (fun j p => ∑ i ∈ u.filter (fun i => i ∈ v j p), w i) := by
  unfold mass avg
  simp only [sum_mul,div_mul_eq_mul_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by split <;> simp

variable (s : Finset ι) (start marks : ι → ℕ)

def sample (j p : ℕ) := chosen s start marks (2^j) p

theorem sampled {i : ι} (hi : i ∈ s) (hm : 1 ≤ marks i) (hu : marks i ≤ 2^28) :
    1/2 ≤ mass (sample s start marks) i := by
  have he : mass (sample s start marks) i =
      ∑ j ∈ range 29, hit (2^(j+1)) (marks i) := by
    unfold mass avg
    apply sum_congr rfl
    intro j _
    simp only [sample,chosen,mem_filter,hi,true_and]
    rw [shifted_sum (by positivity : 0 < (2:ℕ)^j),
      mul_div_cancel_left₀ _ (by positivity),one_mul]
    simp [pow_succ']
  rw [he,hit_sum 29 (by exact_mod_cast hm)]
  have hx : (marks i:ℝ) ≤ 2^28 := by exact_mod_cast hu
  linarith only [hx,min_le_right (1:ℝ) ((marks i:ℝ)/2^29)]

end SAP.Quantitative.Trim
