/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Dyadic

@[expose] public section

/-! The two parity classes for extra tasks. In each class we reserve
a separate height interval for the horizontal fragments of a band. -/
namespace SAP.Outer
open Tiny (pow2 level bracket mono positive)

def block (h : ℚ) := level h / 1604
def parity (h : ℚ) := decide (block h % 2 = 0)
def base (h : ℚ) := pow2 (1604*block h)
def ceiling (h : ℚ) := 2^3206 * base h

theorem base_pos (h : ℚ) : 0 < base h := positive _
theorem cap_pos (h : ℚ) : 0 < ceiling h := mul_pos (by positivity) (base_pos _)
theorem range {h : ℚ} (hh : 0 < h) : base h ≤ h ∧ h < 2^1604*base h := by
  obtain ⟨hl,hu⟩ := bracket hh
  rw [← Tiny.succ] at hu
  have he : (2:ℚ)^1604*base h = pow2 (1604 + 1604*block h) := by
    rw [base,pow2,pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    rfl
  rw [he]
  exact ⟨(mono.monotone (show 1604*block h ≤ level h by unfold block; omega)).trans hl,
    hu.trans_le (mono.monotone (by unfold block; omega))⟩

theorem cap_bound {h : ℚ} (hh : 0 < h) :
    4*((2:ℚ)^1600*h) < ceiling h ∧ ceiling h ≤ 2^3206*h := by
  obtain ⟨hl,hu⟩ := range hh
  refine ⟨?_,mul_le_mul_of_nonneg_left hl (by positivity)⟩
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left hu (by positivity : 0 < (2:ℚ)^1600)) (by norm_num : (0:ℚ) < 4))
  rw [← mul_assoc,← mul_assoc,show (4:ℚ) = 2^2 by norm_num,
    ← pow_add,← pow_add]
  rfl

theorem apart {h k : ℚ} (e : parity h = parity k) (lt : block h < block k) :
    4*ceiling h ≤ base k := by
  have lg : block h + 2 ≤ block k := by
    unfold parity at e
    by_cases hz : block h % 2 = 0
    · have h' := of_decide_eq_true (e.symm.trans (decide_eq_true hz))
      omega
    · have h' := of_decide_eq_false (e.symm.trans (decide_eq_false hz))
      omega
  have l : 3208 + 1604*block h ≤ 1604*block k := by omega
  have hh := mono.monotone l
  rw [pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)] at hh
  rw [ceiling,← mul_assoc,show (4:ℚ) = 2^2 by norm_num,← pow_add]
  exact hh

theorem gap {h k : ℚ} (hh : 0 < h) (hk : 0 < k) (he : parity h = parity k) :
    ceiling h = ceiling k ∨ 4*ceiling h ≤ k ∨ 4*ceiling k ≤ h := by
  rcases lt_trichotomy (block h) (block k) with l | l | l
  · exact .inr (.inl ((apart he l).trans (range hk).1))
  · left; simp only [ceiling,base,l]
  · exact .inr (.inr ((apart he.symm l).trans (range hh).1))

end SAP.Outer
