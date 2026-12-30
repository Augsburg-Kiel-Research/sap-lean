/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBins

@[expose] public section

/-! Numerical constants. Bernoulli's inequalities avoid large rational powers. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

def grid : Mesh := ⟨1+3/2^40,2^43,by norm_num,by decide⟩
def p : ℝ := 1/2^46
def err : ℝ := p^2
def small : ℝ := 1/2^96
def slope : ℝ := 1/2^142
def θ : ℝ := 1/2^146
def δ : ℝ := 1/2^154
def ρ : ℝ := (1/2^160)^2

theorem err_eq : err = 1/2^92 := by norm_num [err,p]
theorem grid_q : grid.q = 1+3/2^40 := rfl
theorem grid_N : grid.N = 2^43 := rfl

theorem grid_range : (2:ℝ)^30 ≤ grid.V ∧ grid.V ≤ 2^37 := by
  let m := (2:ℕ)^35
  have h : (35/32:ℝ) ≤ grid.q^m := by
    refine le_trans ?_ (one_add_mul_le_pow (a := 3/2^40) (by norm_num) m)
    norm_num [m]
  have h' : (29/32:ℝ) ≤ (1-3/2^40)^m := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (a := -(3/2^40)) (by norm_num) m)
    norm_num [m]
  have h'' : (29/32:ℝ)*grid.q^m ≤ 1 := by
    have q : (1-3/2^40)*grid.q ≤ 1 := by rw [grid_q]; norm_num
    have v := pow_le_pow_left₀ (mul_nonneg (by norm_num) grid.qp.le) q m
    rw [mul_pow,one_pow] at v
    exact (mul_le_mul_of_nonneg_right h' (pow_pos grid.qp m).le).trans v
  have hu : grid.q^m ≤ 32/29 := by linarith only [h'']
  rw [Mesh.V,show grid.N = m*256 by decide,pow_mul]
  exact ⟨(by norm_num : (2:ℝ)^30 ≤ (35/32)^256).trans
    (pow_le_pow_left₀ (by norm_num) h _),
    (pow_le_pow_left₀ (pow_pos grid.qp _).le hu 256).trans (by norm_num)⟩

theorem grid_cover : 1 ≤ ρ*grid.V^23 := by
  exact le_trans (by norm_num [ρ] : (1:ℝ) ≤ ρ*((2:ℝ)^30)^23)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) grid_range.1 _)
      (by norm_num [ρ]))

end
end SAP.Quantitative.Saturation
