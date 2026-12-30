/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerIndependence

@[expose] public section

/-! # The biased Fourier expansion on the Boolean cube

Boolean masks index characters. The resolution of the identity is obtained
by multiplying one-bit identities, so it also covers the empty cube.
-/

namespace SAP.Lower.Cube
open Finset
noncomputable section

def law (b : Bool) : ℝ := if b then 2/7 else 5/7
def chi (b : Bool) : ℝ := (if b then 5 else -2)/√10
def basis (a b : Bool) : ℝ := if a then chi b else 1

theorem bit_resolution (x y : Bool) :
    (∑ a, law y * basis a x * basis a y) = if x = y then 1 else 0 := by
  have he : (√10 : ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
  cases x <;> cases y <;> norm_num [Fintype.sum_bool,law,basis,chi] <;>
    field_simp <;> nlinarith

variable {L : Type} [Fintype L] [DecidableEq L]

def weight (y : Cube L) := ∏ i, law (y i)
def character (a y : Cube L) := ∏ i, basis (a i) (y i)
def coeff (f : Cube L → ℝ) (a : Cube L) := ∑ y, weight y * character a y * f y

omit [DecidableEq L] in
theorem weight_nonneg (y : Cube L) : 0 ≤ weight y := by
  exact prod_nonneg fun i _ => by unfold law; split <;> norm_num

theorem weight_sum : ∑ y : Cube L, weight y = 1 := by
  unfold weight
  rw [←Fintype.prod_sum (fun _ : L => law)]
  norm_num [Fintype.sum_bool,law]

theorem resolution (x y : Cube L) :
    (∑ a, weight y * character a x * character a y) = if x = y then 1 else 0 := by
  unfold weight character
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => law (y i) * basis a (x i) * basis a (y i))]
  simp only [bit_resolution,Fintype.prod_ite_zero,prod_const_one,←funext_iff]

theorem inversion (f : Cube L → ℝ) (x : Cube L) :
    (∑ a, coeff f a * character a x) = f x := by
  unfold coeff
  simp only [sum_mul]
  rw [sum_comm]
  have he : ∀ a y, weight y * character a y * f y * character a x =
      weight y * character a x * character a y * f y := by intros;ring
  simp only [he,←sum_mul,resolution]
  simp

theorem parseval (f : Cube L → ℝ) :
    (∑ a, coeff f a ^ 2) = ∑ y, weight y * f y ^ 2 := by
  have he : ∀ a, coeff f a ^ 2 =
      ∑ y, (coeff f a * character a y) * (weight y * f y) := by
    intro a
    rw [sq]
    conv_lhs => rhs; unfold coeff
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [←sum_mul,inversion]; ring

theorem energy (f : Cube L → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∑ a, coeff f a ^ 2 ≤ 1 := by
  rw [parseval,←weight_sum (L := L)]
  refine sum_le_sum fun y _ => ?_
  exact mul_le_of_le_one_right (weight_nonneg y) (by nlinarith [(hf y).1,(hf y).2])

end
end SAP.Lower.Cube
