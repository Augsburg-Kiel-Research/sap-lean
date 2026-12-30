/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsStates
public import SAP.CellsRows

@[expose] public section

/-!
# Choosing the number of tokens

Use one more bit than the binary logarithm rounded down, also when the
padded number of slots is a power of two. This convention permits
integer computations throughout the choice of parameters.
-/

namespace SAP.Cells.Scale

def padded (η : ℚ) (N : ℕ) := ⌈N / η⌉₊
def depth (η : ℚ) (N : ℕ) := (padded η N).log2 + 1
def tokens (η : ℚ) (N : ℕ) := ⌈16 * (depth η N : ℚ) / η^2⌉₊

variable {N m : ℕ} {η : ℚ}

theorem enough (hη : 0 < η) (N : ℕ) : (N:ℚ) ≤ η * padded η N :=
  (div_le_iff₀' hη).mp (Nat.le_ceil _)

theorem padded_ge (hη : 0 < η) (h1 : η ≤ 1) (N : ℕ) : N ≤ padded η N := by
  exact_mod_cast (enough hη N).trans (mul_le_of_le_one_left (by positivity) h1)

theorem padded_le (η : ℚ) (N : ℕ) : padded η N ≤ ⌈1 / η⌉₊ * N := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (1/η)) (Nat.cast_nonneg (α := ℚ) N)
  simpa only [one_div,div_eq_inv_mul,mul_one] using h

theorem leaves (η : ℚ) (N : ℕ) : padded η N ≤ 2 ^ depth η N :=
  Nat.lt_log2_self.le

theorem leaves_le (hη : 0 < η) (h1 : η ≤ 1) (hN : 2 ≤ N) :
    2 ^ depth η N ≤ 2 * padded η N := by
  have hp := padded_ge hη h1 N
  rw [depth,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem enough_tokens (hη : 0 < η) (N : ℕ) :
    (16:ℚ) * depth η N ≤ η^2 * tokens η N :=
  (div_le_iff₀' (pow_pos hη 2)).mp (Nat.le_ceil _)

theorem pays_depth (hη : 0 < η) (h1 : η ≤ 1) (N : ℕ) :
    (depth η N : ℚ) ≤ η * tokens η N := by
  have hv := enough_tokens hη N
  have h := mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith)
    (Nat.cast_nonneg (α := ℚ) (tokens η N))
  linarith [Nat.cast_nonneg (α := ℚ) (depth η N)]

theorem tokens_le (η : ℚ) (N : ℕ) :
    tokens η N ≤ ⌈16/η^2⌉₊ * depth η N := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

/-- Bound on the actual enumerator including repeated states. -/
theorem polynomial (hη : 0 < η) (h1 : η ≤ 1) (hN : 2 ≤ N) (hm : m ≤ N) (k : ℕ) :
    (RecordState.states (tokens η N) m k).length ≤
      ((2*(⌈1/η⌉₊*N))^(2*⌈16/η^2⌉₊) * 2 * (N+1))^k := by
  rw [RecordState.length_states]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul _ (Nat.add_le_add_right hm _)
  rw [pow_succ]
  apply Nat.mul_le_mul_right
  have hd := (leaves_le hη h1 hN).trans (Nat.mul_le_mul_left 2 (padded_le η N))
  apply le_trans _ (Nat.pow_le_pow_left hd (2*⌈16/η^2⌉₊))
  rw [← pow_mul,Nat.mul_comm (depth η N),Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (tokens_le η N))

end SAP.Cells.Scale
