/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGLipschitz
public import SAP.LowerGaussian

@[expose] public section

/-! # The unweighted game to storage approximation gap

All comparison, derivative, boundary, and numerical inequalities have
been discharged. The conclusion is the finite game gap implication. Its
statement does not assume the Unique Games Conjecture.
-/

namespace SAP.Lower.Gaussian
noncomputable section

theorem scores_diagonal : scores diagonalPoint = line z := funext fun _ => score_at_t

theorem diagonal : joint diagonalPoint = G₄ z (1/6) := by
  have hi : inside diagonalPoint := by intro i;norm_num [diagonalPoint,t]
  rw [joint_eq hi,raw,scores_diagonal]
  exact line_four universe_card z (by norm_num) le_rfl

theorem conditional : lambda gradient = 1-G₃ (z*√(7/5)) (1/5) := by
  have he (i : Idx) : gradient diagonalPoint i = G₃ (z*√(7/5)) (1/5) := by
    rw [gradient,scores_diagonal,cond_line]
    exact line_three (erase_card i) _ (by norm_num [Box.Rad])
  unfold lambda
  simp only [he,Finset.sum_const,universe_card,nsmul_eq_mul]
  norm_num

def distribution : Joint := ⟨joint,gradient,hessian,shape,diagonal,conditional⟩

theorem comparison : Interior joint (lambda gradient) := distribution.comparison

end
end SAP.Lower.Gaussian

namespace SAP.Lower.Game

/-- Every rational factor strictly below the threshold separates the
high-value and low-value cases on the constructed integer instances. -/
theorem gap {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819) : Gap ρ :=
  Gaussian.distribution.gap hρ hr

theorem gap_168 : Gap (168/167) := Gaussian.distribution.gap_168

end SAP.Lower.Game
