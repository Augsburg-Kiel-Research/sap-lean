/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCertificate
public import SAP.LowerThresholds

@[expose] public section

/-! # The game-to-storage gap from the orthant identities

The numerical inequalities are consequences of the derivative identities
and the kernel-checked integer estimates. The continuous distribution
function and its derivative identities remain explicit inputs.
-/

namespace SAP.Lower
noncomputable section

structure OrthantData where
  P : ℝ
  F : ℝ → ℝ
  G₂ : ℝ → ℝ → ℝ
  G₃ : ℝ → ℝ → ℝ
  G₄ : ℝ → ℝ → ℝ
  J : Quad → ℝ
  g : Quad → Quad
  H : Quad → Fin 4 → Fin 4 → ℝ
  z : ℝ
  correlation : Box.Radial P F G₂ G₃ G₄
  quantile : Box.cdf P F z = 5/7
  shape : Shape J g H
  diagonal : J diagonalPoint = G₄ z (1/6)
  conditional : lambda g = 1-G₃ (z*√(7/5)) (1/5)

namespace OrthantData
variable (A : OrthantData)

theorem comparison : Interior A.J (lambda A.g) :=
  A.correlation.comparison A.quantile A.shape A.diagonal A.conditional
    Box.shortQ_lower Box.shortLambda_upper

include A in
theorem gap {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819) : Game.Gap ρ :=
  A.comparison.gap hρ hr

include A in
theorem gap_168 : Game.Gap (168/167) := A.comparison.gap_168

end OrthantData
end
end SAP.Lower
