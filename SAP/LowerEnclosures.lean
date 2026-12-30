/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerRadial

@[expose] public section

/-! # Verified numerical scheme for the diagonal and derivative at 5/7 -/

namespace SAP.Lower.Box

def aBox := ofRat 1 6
def cBox := quantile*sqrt ((ofNat 1+aBox)/(ofNat 1-aBox))
def hBox := aBox/(ofNat 1-aBox)

theorem outer_checks :
    aBox.hi ≤ rMax.hi ∧ quantile.hi ≤ vMax.hi ∧
    (argument quantile (full aBox)).hi ≤ vMax.hi ∧
    (adjust (full aBox)).hi ≤ rMax.hi ∧
    cBox.hi ≤ vMax.hi ∧ hBox.hi ≤ rMax.hi ∧
    5*(argument cBox (full hBox)).hi ≤ 6*scale := by decide +kernel

theorem aBox_holds : aBox.Holds (1/6) := by simpa [aBox] using rat_holds 1 6 (by decide)

theorem cBox_holds {z : ℝ} (hz : quantile.Holds z) :
    cBox.Holds (z*√(7/5)) := by
  have he := (one.add aBox_holds).div (one.sub aBox_holds (by norm_num)) (by decide +kernel)
  exact hz.mul (by norm_num at he; exact he.sqrt)

theorem hBox_holds : hBox.Holds (1/5) := by
  have he := aBox_holds.div (one.sub aBox_holds (by norm_num)) (by decide +kernel)
  norm_num at he
  exact he

noncomputable section
namespace Radial
variable {P z : ℝ} {F : ℝ → ℝ} {G₂ G₃ G₄ : ℝ → ℝ → ℝ}
    (A : Radial P F G₂ G₃ G₄)
include A

theorem q_cells (hz : cdf P F z = 5/7) (n : ℕ) (hn' : 0 < n) (inner : Box → Box → Box)
    (hinner : ∀ {v h : Box} {x y : ℝ}, v.Holds x → h.Holds y → v.Within vMax →
      h.Within rMax → (inner v h).Holds (G₂ x y)) :
    let p := ofRat 5 7
    (p*p*p*p - ofNat 6 * quadrature n (ofRat 1 6)
      (fun r => density quantile r * inner (argument quantile r) (r/(ofNat 1-ofNat 2*r)))).Holds (G₄ z (1/6)) := by
  dsimp only
  have hv := A.toNormal.quantile_holds hz
  obtain ⟨hu,hb,hm,hn,_⟩ := outer_checks
  have he : Encloses n aBox (1/6)
      (fun r => density quantile r * inner (argument quantile r) (adjust r))
      (fun r => D P z r * G₂ (B z r) (R r)) := by
    intro i hi s hs
    have hr := cell_holds aBox_holds hn' i hs.1 hs.2
    have hf : (full aBox).Within rMax := ⟨le_rfl,hu⟩
    have hw := cell_within aBox n i hi
    have hl := hw.trans hf
    have hc := argument_within quantile hr hw hf
    have ha := adjust_within hr hw hf
    have hv' : quantile.Within vMax := ⟨Nat.zero_le _,hb⟩
    exact (density_holds A.toNormal.constant hv hr hl hv').mul
      (hinner (argument_holds hv hr hl) (adjust_holds hr hl)
        ⟨Nat.zero_le _,hc.2.trans hm⟩ ⟨Nat.zero_le _,ha.2.trans hn⟩)
  have hy : Rad (1/6) := by unfold Rad;norm_num
  obtain ⟨r,hr,he'⟩ := quadrature_primitive n hn' aBox_holds he (G₄ z) 6
    (fun s hs => A.d₄ z _ (hy.mul hs))
  rw [A.start₄,hz] at he'
  have hn' := A.pos₄ z _ hz hy
  rw [he']
  have h6 : (ofNat 6).Holds 6 := by simpa using nat_holds 6
  have hp : (ofRat 5 7).Holds (5/7) := by simpa using rat_holds 5 7 (by decide)
  have h4 : (ofRat 5 7 * ofRat 5 7 * ofRat 5 7 * ofRat 5 7).Holds ((5/7)^4) := by
    rw [show (5/7:ℝ)^4 = 5/7*(5/7)*(5/7)*(5/7) by ring]
    exact ((hp.mul hp).mul hp).mul hp
  exact h4.sub (h6.mul hr) (by linarith)

theorem q_holds (hz : cdf P F z = 5/7) : qEstimate.Holds (G₄ z (1/6)) :=
  A.q_cells hz 1024 (by decide) g₂ (fun hv hh hb hu => A.two_holds hv hh hb hu)

theorem lambda_holds (hz : cdf P F z = 5/7) :
    lambdaEstimate.Holds (1-G₃ (z*√(7/5)) (1/5)) := by
  have hv := cBox_holds (A.toNormal.quantile_holds hz)
  obtain ⟨_,_,_,_,hb,hu,ha⟩ := outer_checks
  have hr := A.three_holds hv hBox_holds ⟨Nat.zero_le _,hb⟩ ⟨Nat.zero_le _,hu⟩ ha le_rfl
  exact one.sub hr (A.le₃ _ _ (by unfold Rad; norm_num))

end Radial
end
end SAP.Lower.Box
