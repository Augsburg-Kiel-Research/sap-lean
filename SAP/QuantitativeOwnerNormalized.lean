/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerAdjusted
public import SAP.OwnerFinish

@[expose] public section

/-!
Comparison of each benchmark with the normalized gains used in the two-stage random experiment.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint} {U : Layout Q c}
namespace Trial
variable (T : Trial U)

theorem adjusted_bound :
    Q.P.rowB - (Q.X.value Q.P.S - Q.X.value Q.S) - Q.X.value (Q.P.H \ Q.H) +
      Q.X.value U.G - Q.X.value (Q.charged c) - Q.X.value (Q.border c) + T.bonus ≤ T.adjusted := by
  have hh : Q.X.value (Q.P.H \ Q.H) + Q.X.value Q.H = Q.X.value Q.P.H :=
    sum_sdiff (fun _ hi => (Data.propsH hi).1)
  have he : Q.P.rowB = Q.X.value Q.P.H + core Q + Q.X.value Q.P.S := by
    change Q.X.value Q.P.H + Q.X.value Q.P.M/2 + Q.X.value Q.P.I + Q.X.value Q.P.S = _
    unfold core
    ring
  rw [adjusted,T.prize_sum,he]
  linarith only [hh,ordinary_loss Q c]

def result (hp : 0 < Q.X.value Q.P.s) :=
  Q.baseScore hp + wt Q.P U.G - wt Q.P (Q.charged c) - wt Q.P (Q.border c) +
    3*(T.bonus:ℝ)/(Q.X.value Q.P.s:ℝ) - 1/2^90

theorem normalized (hp : 0 < Q.X.value Q.P.s) :
    T.result hp * (Q.X.value Q.P.s:ℝ) ≤ 3*(T.benchmark:ℝ) := by
  have hz : (Q.X.value Q.P.s:ℝ) ≠ 0 := (Rat.cast_pos.mpr hp).ne'
  have hv : 0 ≤ b * (Q.X.value Q.P.s:ℝ) :=
    mul_nonneg (by norm_num [b]) (Rat.cast_nonneg.mpr hp.le)
  have h₁ := Rat.cast_le (K := ℝ) |>.mpr T.adjusted_bound
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr T.budget
  push_cast at h₁ h₂
  rw [result,Data.baseScore]
  change ((Q.P.mass hp).B - (wt Q.P Q.P.S - wt Q.P Q.S) - wt Q.P (Q.P.H \ Q.H) - 6*b +
      wt Q.P U.G - wt Q.P (Q.charged c) - wt Q.P (Q.border c) +
      3*(T.bonus:ℝ)/(Q.X.value Q.P.s:ℝ) - 1/2^90) * _ ≤ _
  simp only [wt,Cutoff.share,sub_mul,add_mul,div_mul_cancel₀ _ hz,Cutoff.score_B Q.P hp]
  linarith only [hv,h₁,h₂]

end Trial
end
end SAP.Quantitative.Owner
