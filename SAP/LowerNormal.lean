/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPrimitiveDeriv

@[expose] public section

/-! # The univariate normal density and the quantile at 5/7 -/

namespace SAP.Lower.Gaussian
open Box Primitive Set
noncomputable section

def angle := integral (fun x => 1/(1+x^2))
def pi := 4*angle 1
def bell (x : ℝ) := Real.exp (-(x^2/2))
def primitive := integral bell
def Φ := cdf pi primitive
def φ (x : ℝ) := bell x / √(2*pi)

theorem angle_arc : Arc angle := by
  have hc : Continuous (fun x : ℝ => 1/(1+x^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x => by
      change 1+x^2 ≠ 0; positivity)
  exact ⟨zero hc,derivative hc⟩

theorem bell_cont : Continuous bell :=
  Real.continuous_exp.comp (((continuous_id.pow 2).div_const 2).neg)

theorem normal : Normal pi primitive :=
  ⟨⟨angle,angle_arc,rfl⟩,zero bell_cont,derivative bell_cont⟩

theorem pi_pos : 0 < pi := by
  have hp := normal.constant.1
  rw [piBox_numbers.1] at hp
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hp) positive.le

theorem phi_pos (x : ℝ) : 0 < φ x :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos (by norm_num) pi_pos))

theorem cdf_deriv (x : ℝ) : HasDerivAt Φ (φ x) x :=
  ((normal.deriv x).div_const _).const_add _

theorem cdf_cont : Continuous Φ :=
  continuous_iff_continuousAt.mpr fun x => (cdf_deriv x).continuousAt

theorem cdf_strict : StrictMono Φ := by
  intro a b hab
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope Φ φ hab cdf_cont.continuousOn
    (fun s _ => cdf_deriv s)
  exact sub_pos.mp (by rw [←(eq_div_iff (sub_pos.mpr hab).ne').mp he]
                       exact mul_pos (phi_pos s) (sub_pos.mpr hab))

theorem exists_z : ∃ z, Φ z = 5/7 := by
  have hp := positive
  have hl := normal.phiAt_holds (grid_holds quantile.lo) (by norm_num [quantile,scale])
  have hu := normal.phiAt_holds (grid_holds quantile.hi) (by norm_num [quantile,scale])
  let a := (quantile.lo:ℝ)/scale
  let b := (quantile.hi:ℝ)/scale
  have he : a ≤ b := by unfold a b; norm_num [quantile,scale]
  have h1 : Φ a ≤ 5/7 := by
    have hh : ((phiAt (exactGrid quantile.lo)).hi:ℝ) * 7 < 5*(scale:ℝ) :=
      by exact_mod_cast quantile_below
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold Φ a
    linarith [hl.2]
  have h2 : 5/7 ≤ Φ b := by
    have hh : 5*(scale:ℝ) < ((phiAt (exactGrid quantile.hi)).lo:ℝ)*7 :=
      by exact_mod_cast quantile_above
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold Φ b
    linarith [hu.1]
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc he cdf_cont.continuousOn ⟨h1,h2⟩
  exact ⟨z,hz⟩

def z := Classical.choose exists_z

theorem quantile_eq : Φ z = 5/7 := Classical.choose_spec exists_z

theorem quantile_interval : Box.quantile.Holds z := normal.quantile_holds quantile_eq

end
end SAP.Lower.Gaussian
