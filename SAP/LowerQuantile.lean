/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPhi
public import SAP.LowerMachin

@[expose] public section

/-! # Kernel-checked bracket for the chosen normal quantile -/

namespace SAP.Lower.Box
noncomputable section

/-- F is the primitive before normalizing by the density constant. -/
structure Normal (P : ℝ) (F : ℝ → ℝ) : Prop where
  angle : ∃ A : ℝ → ℝ, Arc A ∧ P = 4*A 1
  zero : F 0 = 0
  deriv : ∀ x, HasDerivAt F (Real.exp (-(x^2/2))) x

def cdf (P : ℝ) (F : ℝ → ℝ) (x : ℝ) := 1/2 + F x / √(2*P)

variable {P : ℝ} {F : ℝ → ℝ}

theorem Normal.constant (A : Normal P F) : piBox.Holds P := by
  obtain ⟨B,hB,hP⟩ := A.angle
  rw [hP]
  exact hB.pi_box

theorem Normal.mono (A : Normal P F) : Monotone (cdf P F) := by
  intro x y h
  have he := scalar_compare _ _ (fun t =>
    ((A.deriv (x+t)).comp t ((hasDerivAt_id' t).const_add x)))
    (fun t _ => mul_nonneg (Real.exp_pos _).le zero_le_one) (y-x) (sub_nonneg.mpr h)
  have hh : F x ≤ F y := by simpa using he
  exact add_le_add_right (div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)) _

set_option maxHeartbeats 500000 in
theorem denominator_pos : 0 < (sqrt (ofNat 2*piBox)).lo := by decide +kernel

theorem Normal.phiAt_holds (A : Normal P F) {v : Box} {x : ℝ} (hv : v.Holds x)
    (hx : x ≤ 6/5) : (phiAt v).Holds (cdf P F x) := by
  have h2 : (ofNat 2).Holds 2 := by simpa using nat_holds 2
  have h12 : (ofRat 1 2).Holds (1/2) := by simpa using rat_holds 1 2 (by decide)
  have hm : (v*v/ofNat 2).Holds (x^2/2) := by
    rw [sq];simpa using (hv.mul hv).div_nat 2 (by decide)
  have hl : x^2/2 ≤ 1 := by nlinarith [hv.nonneg]
  have hd : Monotone oddDivisor := fun i j h => by unfold oddDivisor;omega
  exact h12.add ((series_holds hv hm hl hd rfl 6 (by decide)
    (phi_enclosed A.zero A.deriv _ hv.nonneg)).div ((h2.mul A.constant).sqrt) denominator_pos)

theorem Normal.phi_holds (A : Normal P F) {v : Box} {x : ℝ} (hv : v.Holds x)
    (hx : 5*v.hi ≤ 6*scale) : (phi v).Holds (cdf P F x) := by
  refine monotone_holds hv A.mono ?_
  intro i hi
  refine A.phiAt_holds (grid_holds i) ?_
  have h : v.lo ≤ v.hi := by exact_mod_cast hv.1.trans hv.2
  simp at hi
  have hm : (5:ℝ)*i ≤ 6*(scale:ℝ) := by exact_mod_cast (show 5*i ≤ 6*scale by omega)
  rw [div_le_iff₀ positive]
  linarith

set_option maxHeartbeats 2000000 in
theorem quantile_below : (phiAt (exactGrid quantile.lo)).hi * 7 < 5*scale := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem quantile_above : 5*scale < (phiAt (exactGrid quantile.hi)).lo * 7 := by decide +kernel

theorem Normal.quantile_holds (A : Normal P F) {z : ℝ} (hz : cdf P F z = 5/7) :
    quantile.Holds z := by
  have hp := positive
  have hl := A.phiAt_holds (grid_holds quantile.lo) (by norm_num [quantile,scale])
  have hu := A.phiAt_holds (grid_holds quantile.hi) (by norm_num [quantile,scale])
  constructor
  · have hb : ((phiAt (exactGrid quantile.lo)).hi:ℝ) * 7 < 5*(scale:ℝ) :=
      by exact_mod_cast quantile_below
    have hh : (quantile.lo:ℝ)/scale ≤ z := by
      by_contra! h
      have hh := A.mono h.le
      rw [hz] at hh
      linarith [hl.2,mul_le_mul_of_nonneg_left hh hp.le]
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hh
  · have hb : 5*(scale:ℝ) < ((phiAt (exactGrid quantile.hi)).lo:ℝ)*7 :=
      by exact_mod_cast quantile_above
    have hh : z ≤ (quantile.hi:ℝ)/scale := by
      by_contra! h
      have hh := A.mono h.le
      rw [hz] at hh
      linarith [hu.1,mul_le_mul_of_nonneg_left hh hp.le]
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp hh

end
end SAP.Lower.Box
