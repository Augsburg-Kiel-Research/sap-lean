/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerParameters

@[expose] public section

/-! # Exact normalization by the angular integral on a square -/

namespace SAP.Lower.Gaussian
open Primitive Set
noncomputable section

def kernel (x t : ℝ) := bell x * bell (x*t) / (1+t^2)
def slopeK (x t : ℝ) := -bell x * (bell (x*t)*x)
def corner (x : ℝ) := unit (kernel x)

theorem bell_deriv (x : ℝ) : HasDerivAt bell (-x*bell x) x := by
  have he := (Real.hasDerivAt_exp _).comp x (((hasDerivAt_id' x).fun_pow 2).div_const 2).neg
  exact he.congr_deriv (by norm_num [bell];ring)

theorem kernel_cont (x : ℝ) : Continuous (kernel x) :=
  (continuous_const.mul (bell_cont.comp (continuous_const.mul continuous_id))).div
    (continuous_const.add (continuous_id.pow 2)) (fun t => by change 1+t^2 ≠ 0;positivity)

theorem slopeK_cont : Continuous (fun p : ℝ × ℝ => slopeK p.1 p.2) :=
  (bell_cont.comp continuous_fst).neg.mul
    ((bell_cont.comp (continuous_fst.mul continuous_snd)).mul continuous_fst)

theorem kernel_deriv (x t : ℝ) : HasDerivAt (fun y => kernel y t) (slopeK x t) x := by
  have he := ((bell_deriv x).fun_mul
    ((bell_deriv (x*t)).comp x ((hasDerivAt_id' x).mul_const t))).div_const (1+t^2)
  refine he.congr_deriv ?_
  unfold slopeK
  dsimp
  field_simp
  ring

theorem corner_deriv (x : ℝ) : HasDerivAt corner (-bell x * primitive x) x := by
  have hc : Continuous (slopeK x) := slopeK_cont.comp (continuous_const.prodMk continuous_id)
  have he := unit_deriv kernel slopeK x (r := 1) zero_lt_one (fun u _ => kernel_cont u)
    (fun u _ t _ => kernel_deriv u t) hc slopeK_cont.continuousOn
  have hu : ∀ t, HasDerivAt (fun b => -bell x * primitive (x*b)) (slopeK x t) t := by
    intro t
    have hh := ((derivative bell_cont (x*t)).comp t ((hasDerivAt_id' t).const_mul x)).const_mul
      (-bell x)
    exact hh.congr_deriv (by simp [slopeK])
  exact he.congr_deriv (by rw [unit_eq hc _ hu];simp [primitive,zero bell_cont])

theorem corner_zero : corner 0 = angle 1 := by
  have he : kernel 0 = fun t => 1/(1+t^2) := by ext;simp [kernel,bell]
  rw [corner,he]
  rfl

theorem corner_identity (x : ℝ) : corner x = pi/4 - (primitive x)^2/2 := by
  let f := fun y => -bell y * primitive y
  have hc : Continuous f :=
    bell_cont.neg.mul (continuous_iff_continuousAt.mpr fun y => (derivative bell_cont y).continuousAt)
  have hh : ∀ y, HasDerivAt (fun t => -(primitive t)^2/2) (f y) y := by
    intro y
    refine (((derivative bell_cont y).fun_pow 2).neg.div_const 2).congr_deriv ?_
    unfold f primitive
    norm_num
    ring
  have h1 := unique hc corner corner_deriv x
  have h2 := unique hc _ hh x
  rw [corner_zero] at h1
  rw [show primitive 0 = 0 from zero bell_cont] at h2
  unfold pi
  linarith

theorem corner_bound (x : ℝ) : 0 ≤ corner x ∧ corner x ≤ bell x := by
  refine unit_bound (kernel_cont x) fun t _ => ?_
  have h1 : 0 < bell x := Real.exp_pos _
  have h2 : 0 < bell (x*t) := Real.exp_pos _
  have h3 : bell (x*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x*t)])
  unfold kernel
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) h1.le)⟩

end
end SAP.Lower.Gaussian
