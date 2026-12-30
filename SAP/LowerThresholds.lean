/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerFiniteGrid

@[expose] public section

/-! # The finite tests needed for the strict gap -/

namespace SAP.Lower.Box
noncomputable section

theorem lower_q {a : Box} {x : ℝ} (ha : a.Holds x)
    (hl : 19779*scale ≤ 100000*a.lo) : (q₀:ℝ) ≤ x := by
  have he : 19779*(scale:ℝ) ≤ 100000*a.lo := by exact_mod_cast hl
  apply (mul_le_mul_iff_right₀ positive).mp
  norm_num [q₀]
  linarith [ha.1]

theorem upper_slope {a : Box} {x : ℝ} (ha : a.Holds x)
    (hu : 10000*a.hi ≤ 6273*scale) : x ≤ (slope:ℝ) := by
  have he : 10000*(a.hi:ℝ) ≤ 6273*(scale:ℝ) := by exact_mod_cast hu
  apply (mul_le_mul_iff_right₀ positive).mp
  norm_num [slope]
  linarith [ha.2]

theorem Radial.comparison {P z : ℝ} {F : ℝ → ℝ} {G₂ G₃ G₄ : ℝ → ℝ → ℝ}
    (A : Radial P F G₂ G₃ G₄) (hz : cdf P F z = 5/7)
    {J : Quad → ℝ} {g : Quad → Quad} {H : Quad → Fin 4 → Fin 4 → ℝ}
    (S : Shape J g H)
    (hj : J diagonalPoint = G₄ z (1/6))
    (hg : lambda g = 1-G₃ (z*√(7/5)) (1/5))
    (hl : 19779*scale ≤ 100000 * (gridQ outer 768).lo)
    (hu : 10000 * shortLambda.hi ≤ 6273*scale) : Interior J (lambda g) := by
  have hq := lower_q (A.shortQ_holds hz 768 (by decide)) hl
  have hd := A.shortLambda_holds hz
  exact S.interior (hj.symm ▸ hq) (hg.symm ▸ hd.nonneg) (hg.symm ▸ upper_slope hd hu)

end
end SAP.Lower.Box
