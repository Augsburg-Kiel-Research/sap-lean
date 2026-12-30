/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerVerified
public import SAP.LowerRadialValues

@[expose] public section

/-! # Verified bounds for the Gaussian correlation integrals -/

namespace SAP.Lower.Gaussian
open Box
noncomputable section

theorem q_bound : (q₀:ℝ) ≤ G₄ z (1/6) :=
  lower_q (radial.shortQ_holds quantile_eq 768 (by decide)) shortQ_lower

theorem slope_bound : 0 ≤ 1-G₃ (z*√(7/5)) (1/5) ∧
    1-G₃ (z*√(7/5)) (1/5) ≤ (slope:ℝ) := by
  have hh := radial.shortLambda_holds quantile_eq
  exact ⟨hh.nonneg,upper_slope hh shortLambda_upper⟩

/-- The diagonal and conditional identities connect the joint distribution
to the one-dimensional integrals. -/
structure Joint where
  J : Quad → ℝ
  g : Quad → Quad
  H : Quad → Fin 4 → Fin 4 → ℝ
  shape : Shape J g H
  diagonal : J diagonalPoint = G₄ z (1/6)
  conditional : lambda g = 1-G₃ (z*√(7/5)) (1/5)

namespace Joint
variable (A : Joint)

def data : OrthantData :=
  ⟨pi,primitive,G₂,G₃,G₄,A.J,A.g,A.H,z,radial,quantile_eq,A.shape,A.diagonal,A.conditional⟩

theorem comparison : Interior A.J (lambda A.g) := A.data.comparison

include A in
theorem gap {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819) : Game.Gap ρ :=
  A.data.gap hρ hr

include A in
theorem gap_168 : Game.Gap (168/167) := A.data.gap_168

end Joint
end
end SAP.Lower.Gaussian
