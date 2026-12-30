/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.First

@[expose] public section

/-! Address scales for the second comparison. Use the difference of the
two binary lengths, adjusted by at most one exact comparison. -/
namespace SAP.Tiny

def pow2 (k : ℤ) := (2 : ℚ)^k
def guess (s : ℚ) : ℤ := (Nat.log 2 s.num.natAbs : ℤ) - Nat.log 2 s.den
def level (s : ℚ) := if pow2 (guess s) ≤ s then guess s else guess s - 1

theorem positive (k : ℤ) : 0 < pow2 k := zpow_pos (by norm_num : (0:ℚ) < 2) _
theorem succ (k : ℤ) : pow2 (k+1) = 2*pow2 k := by
  rw [pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_one,mul_comm]; rfl

theorem mono : StrictMono pow2 := fun _ _ h => zpow_lt_zpow_right₀ (by norm_num : (1:ℚ) < 2) h

theorem level_bound (s : ℚ) :
    -(Nat.log 2 s.den : ℤ)-1 ≤ level s ∧ level s ≤ (Nat.log 2 s.num.natAbs : ℤ) := by
  unfold level guess
  split <;> omega

theorem binary {u : ℕ} (h : 0 < u) :
    pow2 (Nat.log 2 u) ≤ u ∧ (u:ℚ) < 2 * pow2 (Nat.log 2 u) := by
  rw [pow2,zpow_natCast]
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  · have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
    rw [pow_succ,mul_comm] at hh
    exact_mod_cast hh

theorem bracket {s : ℚ} (hs : 0 < s) : pow2 (level s) ≤ s ∧ s < 2 * pow2 (level s) := by
  have hn := Rat.num_pos.mpr hs
  have hx : (s.num.natAbs:ℚ) = s * s.den := by
    have e : (s.num.natAbs:ℤ) = s.num := by rw [Int.natCast_natAbs,abs_of_pos hn]
    rw [← (div_eq_iff (by exact_mod_cast s.den_pos.ne' : (s.den:ℚ) ≠ 0)).mp s.num_div_den]
    rw [← Int.cast_natCast,e]
  obtain ⟨hl,hu⟩ := binary (show 0 < s.num.natAbs by omega)
  rw [hx] at hl hu
  obtain ⟨hd,hD⟩ := binary s.den_pos
  have hd' := positive (Nat.log 2 s.den)
  have he : pow2 (guess s) = pow2 (Nat.log 2 s.num.natAbs) / pow2 (Nat.log 2 s.den) :=
    zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0) _ _
  have small : pow2 (guess s) ≤ 2*s := by
    rw [he, div_le_iff₀ hd']
    linarith only [hl,mul_lt_mul_of_pos_left hD hs]
  have large : s < 2 * pow2 (guess s) := by
    rw [he,← mul_div_assoc,lt_div_iff₀ hd']
    linarith only [hu,mul_le_mul_of_nonneg_left hd hs.le]
  unfold level
  split
  next h => exact ⟨h,large⟩
  next h =>
    have e : 2*pow2 (guess s - 1) = pow2 (guess s) := by rw [←succ,sub_add_cancel]
    constructor <;> linarith

end SAP.Tiny
