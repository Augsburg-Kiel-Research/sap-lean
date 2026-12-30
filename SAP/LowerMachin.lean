/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerExp
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # The tangent addition identity and alternating arctangent estimates -/

namespace SAP.Lower.Box
open Set
noncomputable section

def Arc (A : ℝ → ℝ) : Prop :=
  A 0 = 0 ∧ ∀ x, HasDerivAt A (1/(1+x^2)) x

theorem Arc.add {A : ℝ → ℝ} (h : Arc A) {x c : ℝ} (hx : 0 < x)
    (hc : 0 ≤ c) (hu : x*c < 1) : A ((x+c)/(1-x*c)) = A x + A c := by
  let f := fun y => A ((y+c)/(1-y*c)) - A y
  have he : ∀ y ∈ Icc 0 x, HasDerivAt f 0 y := by
    intro y hy
    have hpos : 0 < 1-y*c := sub_pos.mpr
      ((mul_le_mul_of_nonneg_right hy.2 hc).trans_lt hu)
    have h1 := (hasDerivAt_id' y).add_const c
    have h2 := ((hasDerivAt_id' y).mul_const c).const_sub 1
    have hd := ((h.2 _).comp y (h1.div h2 hpos.ne')).sub (h.2 y)
    refine hd.congr_deriv ?_
    dsimp only [Pi.div_apply]
    field_simp
    ring
  obtain ⟨y,_,ht⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hx
    (fun z hz => (he z hz).continuousAt.continuousWithinAt)
    (fun z hz => he z (Ioo_subset_Icc_self hz))
  have hz := (eq_div_iff (sub_pos.mpr hx).ne').mp ht
  simp [f,h.1] at hz
  linarith

theorem Arc.machin {A : ℝ → ℝ} (h : Arc A) :
    4*A 1 = 16*A (1/5) - 4*A (1/239) := by
  have h1 := h.add (x := 1/5) (c := 1/5) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.add (x := 5/12) (c := 5/12) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h.add (x := 1) (c := 1/239) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2 h3
  linarith

def arcPoly : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => arcPoly n x + (-1)^n * x^(2*n+1)/((2:ℝ)*n+1)

theorem arcPoly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (arcPoly n) ((1-(-x^2)^n)/(1+x^2)) x := by
  induction n with
  | zero => simpa [arcPoly] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    rw [arcPoly]
    have he := ih.add ((((hasDerivAt_id' x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const
      (2*(n:ℝ)+1))
    refine he.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ (-x^2),neg_pow,←pow_mul]
    field_simp
    ring

theorem arcPoly_zero (n : ℕ) : arcPoly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [arcPoly,ih]

theorem Arc.bounds {A : ℝ → ℝ} (h : Arc A) (x : ℝ) (hx : 0 ≤ x) :
    arcPoly 20 x ≤ A x ∧ A x ≤ arcPoly 21 x := by
  constructor
  · have hh := scalar_compare _ _ (fun t => (h.2 t).sub (arcPoly_deriv 20 t))
      (fun t _ => by
        rw [←sub_div]
        apply div_nonneg
        · rw [sub_sub_cancel]
          positivity
        · positivity) x hx
    simpa [arcPoly_zero,h.1] using hh
  · have hh := scalar_compare _ _ (fun t => (arcPoly_deriv 21 t).sub (h.2 t))
      (fun t _ => by
        rw [←sub_div]
        apply div_nonneg
        · rw [neg_pow];norm_num;positivity
        · positivity) x hx
    simpa [arcPoly_zero,h.1] using hh

theorem piBox_numbers :
    piBox.lo = 314159265358979323656 ∧ piBox.hi = 314159265358979324044 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem arc_numeric :
    314159265358979323656 ≤ (scale:ℝ)*(16*arcPoly 20 (1/5) - 4*arcPoly 21 (1/239)) ∧
    (scale:ℝ)*(16*arcPoly 21 (1/5) - 4*arcPoly 20 (1/239)) ≤ 314159265358979324044 := by
  norm_num [scale,arcPoly]

theorem Arc.pi_box {A : ℝ → ℝ} (h : Arc A) : piBox.Holds (4*A 1) := by
  obtain ⟨hl,hu⟩ := h.bounds (1/5) (by norm_num)
  obtain ⟨hl',hu'⟩ := h.bounds (1/239) (by norm_num)
  unfold Holds
  rw [h.machin,piBox_numbers.1,piBox_numbers.2]
  push_cast
  constructor
  · exact arc_numeric.1.trans (mul_le_mul_of_nonneg_left (by linarith) positive.le)
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith) positive.le) arc_numeric.2

end
end SAP.Lower.Box
