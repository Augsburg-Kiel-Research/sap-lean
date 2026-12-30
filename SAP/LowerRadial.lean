/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerDensity

@[expose] public section

/-! # The correlation integral identities imply interval enclosures

This uses derivative identities on the correlation parameter, without an
assumption about the error of a numerical quadrature method.
-/

namespace SAP.Lower.Box
open Set
noncomputable section

def Rad (r : ℝ) := 0 ≤ r ∧ r ≤ 26/100

/-- Scalar orthant data for dimensions two through four, with correlation
parameter r corresponding to pairwise correlation -r. -/
structure Radial (P : ℝ) (F : ℝ → ℝ) (G₂ G₃ G₄ : ℝ → ℝ → ℝ) : Prop extends Normal P F where
  start₂ : ∀ v, G₂ v 0 = cdf P F v ^ 2
  start₃ : ∀ v, G₃ v 0 = cdf P F v ^ 3
  start₄ : ∀ v, G₄ v 0 = cdf P F v ^ 4
  pos₂ : ∀ v r, 0 ≤ v → Rad r → 0 ≤ G₂ v r
  pos₃ : ∀ v r, 0 ≤ v → Rad r → r ≤ 1/5 → 0 ≤ G₃ v r
  pos₄ : ∀ v r, cdf P F v = 5/7 → Rad r → 0 ≤ G₄ v r
  le₃ : ∀ v r, Rad r → G₃ v r ≤ 1
  d₂ : ∀ v r, Rad r → HasDerivAt (G₂ v) (-D P v r) r
  d₃ : ∀ v r, Rad r → HasDerivAt (G₃ v) (-3 * (D P v r * cdf P F (B v r))) r
  d₄ : ∀ v r, Rad r → HasDerivAt (G₄ v) (-6 * (D P v r * G₂ (B v r) (R r))) r

variable {P : ℝ} {F : ℝ → ℝ} {G₂ G₃ G₄ : ℝ → ℝ → ℝ}
    {v h : Box} {x y : ℝ}

theorem rad_of_within (hh : h.Holds y) (hu : h.Within rMax) : Rad y := by
  refine ⟨hh.nonneg,hh.upper (b := ofRat 26 100) ?_ (hu.2.trans ?_)⟩
  · simpa using rat_holds 26 100 (by decide)
  · decide +kernel

theorem Rad.mul {z : ℝ} (hy : Rad y) (hz : z ∈ Icc (0:ℝ) 1) : Rad (y*z) :=
  ⟨mul_nonneg hy.1 hz.1,(mul_le_of_le_one_right hy.1 hz.2).trans hy.2⟩

theorem vMax_bound (hu : v.Within vMax) : 5*v.hi ≤ 6*scale :=
  (Nat.mul_le_mul_left 5 hu.2).trans (by decide +kernel)

namespace Radial
variable (A : Radial P F G₂ G₃ G₄)
include A

theorem two_cells (n : ℕ) (hn : 0 < n) (hv : v.Holds x) (hh : h.Holds y) (hb : v.Within vMax)
    (hu : h.Within rMax) :
    (phi v*phi v - quadrature n h (density v)).Holds (G₂ x y) := by
  have he : Encloses n h y (density v) (D P x) := by
    intro i hi s hs
    have hr := cell_holds hh hn i hs.1 hs.2
    exact density_holds A.toNormal.constant hv hr
      ((cell_within h n i hi).trans ⟨le_rfl,hu.2⟩) hb
  have hy := rad_of_within hh hu
  obtain ⟨r,hr,he'⟩ := quadrature_primitive n hn hh he (G₂ x) 1
    (fun s hs => by simpa using A.d₂ x _ (hy.mul hs))
  have hp := A.toNormal.phi_holds hv (vMax_bound hb)
  rw [A.start₂,sq,one_mul] at he'
  have hn := A.pos₂ x y hv.nonneg hy
  rw [he']
  exact (hp.mul hp).sub hr (by linarith)

theorem two_holds (hv : v.Holds x) (hh : h.Holds y) (hb : v.Within vMax)
    (hu : h.Within rMax) : (g₂ v h).Holds (G₂ x y) :=
  A.two_cells 96 (by decide) hv hh hb hu

theorem three_cells (n : ℕ) (hn : 0 < n) (hv : v.Holds x) (hh : h.Holds y) (hb : v.Within vMax)
    (hu : h.Within rMax) (ha : 5*(argument v (full h)).hi ≤ 6*scale) (hsmall : y ≤ 1/5) :
    (phi v*phi v*phi v - ofNat 3 *
      quadrature n h (fun r => density v r * phi (argument v r))).Holds (G₃ x y) := by
  have he : Encloses n h y (fun r => density v r * phi (argument v r))
      (fun r => D P x r * cdf P F (B x r)) := by
    intro i hi s hs
    have hr := cell_holds hh hn i hs.1 hs.2
    have hf : (full h).Within rMax := ⟨le_rfl,hu.2⟩
    have hl := (cell_within h n i hi).trans hf
    have hm := argument_within v hr (cell_within h n i hi) hf
    exact (density_holds A.toNormal.constant hv hr hl hb).mul
      (A.toNormal.phi_holds (argument_holds hv hr hl) ((Nat.mul_le_mul_left 5 hm.2).trans ha))
  have hy := rad_of_within hh hu
  obtain ⟨r,hr,he'⟩ := quadrature_primitive n hn hh he (G₃ x) 3
    (fun s hs => A.d₃ x _ (hy.mul hs))
  have hp := A.toNormal.phi_holds hv (vMax_bound hb)
  rw [A.start₃,pow_succ,sq] at he'
  have hn := A.pos₃ x y hv.nonneg hy hsmall
  rw [he']
  have h3 : (ofNat 3).Holds 3 := by simpa using nat_holds 3
  exact ((hp.mul hp).mul hp).sub (h3.mul hr) (by linarith)

theorem three_holds (hv : v.Holds x) (hh : h.Holds y) (hb : v.Within vMax)
    (hu : h.Within rMax) (ha : 5*(argument v (full h)).hi ≤ 6*scale) (hsmall : y ≤ 1/5) :
    (g₃ v h).Holds (G₃ x y) :=
  A.three_cells 1024 (by decide) hv hh hb hu ha hsmall

end Radial
end
end SAP.Lower.Box
