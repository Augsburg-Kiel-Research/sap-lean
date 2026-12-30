/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointPins
public import SAP.JointChoose

@[expose] public section

/-! The retained eighth-shift classes, two witness directions and two
sides together lose a factor of at most 64. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

structure Visible (R : Pins P y D a B) (U : Finset ι) (d : Bool) (w : ι → Bool) : Prop where
  sub : U ⊆ deleted P y D B a
  unobstructed : ∀ i ∈ U, R.view.trace.clear U d i
  color : ∀ i ∈ U, Color.Good P.X R.floor i w

theorem side (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (B : ℚ) :
    ∃ a : Bool, P.X.value (deleted P y D B false) + P.X.value (deleted P y D B true) ≤
      2 * P.X.value (deleted P y D B a) := by
  rcases le_total (P.X.value (deleted P y D B false)) (P.X.value (deleted P y D B true)) with h|h
  · exact ⟨true,by linarith⟩
  · exact ⟨false,by linarith⟩

theorem Pins.wide (R : Pins P y D a K) (hi : i ∈ deleted P y D K a) :
    256*P.X.height i ≤ P.X.height (R.floor i) := by
  have he := (R.pair i hi).wide R.fits R.sides R.valid (Pins.sub hi)
  have hl : 4 ≤ (K:ℝ) := by
    rw [K,Rat.cast_pow,Rat.cast_ofNat,show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [Rat.cast_mul,Rat.cast_ofNat]
  linarith only [he,mul_le_mul_of_nonneg_right hl (P.X.height_pos i).le,P.X.height_pos i]

theorem visibility (hy : P.X.Fits P.s y) (hd : Sides P y D) (ids : List ι)
    (all : ∀ i, i ∈ ids) :
    ∃ (a : Bool) (R : Pins P y D a K) (U : Finset ι) (d : Bool),
      ∃ w ∈ Color.colors P.X ids, Visible R U d w ∧
        P.X.value (deleted P y D K false) + P.X.value (deleted P y D K true) ≤
          64 * P.X.value U := by
  obtain ⟨a,hs⟩ := side P y D K
  obtain ⟨R⟩ := Pins.exists_pins hy hd a k_valid
  obtain ⟨d,V,hv,hc,he⟩ := R.view.ordered.six P.X
  obtain ⟨w,hw,U,hu,hg,hi⟩ := Color.choose P.X ids all V R.floor (fun _ h => R.wide (hv h))
  exact ⟨a,R,U,d,w,hw,⟨hu.trans hv,fun i h j hj => hc i (hu h) j (hu hj),hg⟩,
    by linarith only [hs,he,hi]⟩

end SAP.Joint
