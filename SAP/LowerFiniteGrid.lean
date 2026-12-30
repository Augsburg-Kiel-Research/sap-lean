/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerEnclosures
public import SAP.LowerGrid

@[expose] public section

/-! # Soundness of the reduced quadrature grids -/

namespace SAP.Lower.Box.Radial
noncomputable section

variable {P z : ℝ} {F : ℝ → ℝ} {G₂ G₃ G₄ : ℝ → ℝ → ℝ}
    (A : Radial P F G₂ G₃ G₄)
include A

theorem shortQ_holds (hz : cdf P F z = 5/7) (n : ℕ) (hn : 0 < n) :
    (gridQ outer n).Holds (G₄ z (1/6)) := by
  unfold gridQ outer
  exact A.q_cells hz n hn short₂
    (fun hv hh hb hu => A.two_cells 8 (by decide) hv hh hb hu)

theorem short₃_holds {v h : Box} {x y : ℝ} (hv : v.Holds x) (hh : h.Holds y)
    (hb : v.Within vMax) (hu : h.Within rMax)
    (ha : 5*(argument v (full h)).hi ≤ 6*scale) (hsmall : y ≤ 1/5) : (short₃ v h).Holds (G₃ x y) :=
  A.three_cells 80 (by decide) hv hh hb hu ha hsmall

theorem shortLambda_holds (hz : cdf P F z = 5/7) :
    shortLambda.Holds (1-G₃ (z*√(7/5)) (1/5)) := by
  have hv := cBox_holds (A.toNormal.quantile_holds hz)
  obtain ⟨_,_,_,_,hb,hu,ha⟩ := outer_checks
  have hr := A.short₃_holds hv hBox_holds ⟨Nat.zero_le _,hb⟩ ⟨Nat.zero_le _,hu⟩ ha le_rfl
  exact one.sub hr (A.le₃ _ _ (by unfold Rad; norm_num))

end
end SAP.Lower.Box.Radial
