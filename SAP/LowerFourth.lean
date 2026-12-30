/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPolynomial

@[expose] public section

/-! # The one-bit fourth moment and the weighted coefficient norm -/

namespace SAP.Lower.Cube
open Function Finset
noncomputable section

theorem bit_fourth (a b : ℝ) :
    2/7*(a+chi true*b)^4 + 5/7*(a+chi false*b)^4 ≤ (a^2+4*b^2)^2 := by
  let t : ℝ := √10
  have he : t^2 = 10 := Real.sq_sqrt (by norm_num)
  have hc : chi true = t/2 := by
    change (5:ℝ)/t = t/2
    have hp : 0 < t := by unfold t;positivity
    field_simp
    linarith
  have hc' : chi false = -t/5 := by
    change (-2:ℝ)/t = -t/5
    have hp : 0 < t := by unfold t;positivity
    field_simp
    linarith
  rw [hc,hc']
  have h1 : t^3 = 10*t := by rw [pow_succ,he]
  have h2 : t^4 = 100 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,he]; norm_num
  have h : 0 ≤ 2*(a*b - 3*t/10*b^2)^2 + (123:ℝ)/10*b^4 := by positivity
  ring_nf at h ⊢
  simp only [he,h1,h2] at h ⊢
  linarith

variable {L : Type} [Fintype L] [DecidableEq L]

def charge (c : Cube L → ℝ) := ∑ a, 4 ^ degree a * c a ^ 2

def Supported (c : Cube L → ℝ) (S : Finset L) :=
  ∀ a, c a ≠ 0 → ∀ i, a i = true → i ∈ S

omit [Fintype L] in
theorem part_supported {i : L} {S : Finset L} {c : Cube L → ℝ} (b : Bool)
    (hc : Supported c (insert i S)) : Supported (part i b c) S := by
  intro a ha j hj
  unfold part at ha
  split at ha
  · rename_i hi
    have hn : j ≠ i := by rintro rfl; simp [hi] at hj
    exact (mem_insert.mp (hc _ ha j (by simp [update_of_ne hn,hj]))).resolve_left hn
  · contradiction

theorem charge_nonneg (c : Cube L → ℝ) : 0 ≤ charge c :=
  sum_nonneg fun _ _ => by positivity

theorem charge_split (i : L) (c : Cube L → ℝ) :
    charge c = charge (part i false c) + 4*charge (part i true c) := by
  unfold charge
  conv_lhs => rw [←sum_filter_add_sum_filter_not univ (fun a : Cube L => a i = false)]
  simp only [Bool.not_eq_false]
  congr 1
  · rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a i = false
    · simp [part,ha,show update a i false = a by rw [← ha,update_eq_self]]
    · simp [part,ha]
  · rw [←part_sum i true (fun a => 4 ^ degree a * c a ^ 2),mul_sum,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a i = false
    · simp only [part,ha,ite_true,update_degree i a ha,pow_succ];ring
    · simp [part,ha]

theorem charge_degree (c : Cube L → ℝ) (h : ℕ) (hc : ∀ a, c a ≠ 0 → degree a ≤ h) :
    charge c ≤ 4^h * (expect fun y => poly c y ^ 2) := by
  rw [poly_l2,mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : c a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hc a ha)) (sq_nonneg _)

end
end SAP.Lower.Cube
