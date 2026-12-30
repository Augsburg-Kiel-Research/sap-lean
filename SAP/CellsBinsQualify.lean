/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsMinima

@[expose] public section

/-! The scale assigned by both lifetime tests covers the original inward endpoint. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

variable {Q} {A i j k : ι}

theorem band_below (hi : Q.Near i) (ha : Q.D i = Q.a) (h : Q.Touch i A) (hj : j ∈ Q.F)
    (hl : (1-θ)*Q.band A ≤ Q.h j) : Q.b i < Q.h j := by
  by_contra! hh
  have he := (elevated hi.1).2.1.trans (h.floor hi.1 ha)
  rcases Q.labels A with hs|hs|hs
  · rw [(major_room hs).1] at hl
    unfold θ at hl
    exact forbidden hi.1 ha h hj hh (by
      unfold fineδ
      linarith only [hl,(propsH h.1).2.2.1])
  · rw [(minor_room hs).1] at hl
    have hu := side_bound h.1 hs
    unfold small θ at hl
    unfold δ at hu
    linarith only [hl,hu,hh,he,(propsH h.1).2.2.1]
  · rw [(plain_room hs).1] at hl
    have hn := no_width h.1 hs (height_colored hj) (hh.trans (he.trans (normal_upper h.1)))
    change Q.h j < 99/100*Q.normal A at hn
    unfold θ at hl
    linarith only [hl,hn,Q.X.height_pos j]

theorem first_below (hi : Q.Near i) (ha : Q.D i = Q.a) (hj : j ∈ Q.F)
    (hl : (1-θ)*Q.first i ≤ Q.h j) : Q.b i < Q.h j := by
  by_contra! hh
  rcases first_witness hi with ⟨A,hA,e⟩|⟨A,k,hk,e⟩
  · rw [←e] at hl
    unfold θ at hl
    exact forbidden hi.1 ha hA hj hh (by
      unfold fineδ
      linarith only [hl,(propsH hA.1).2.2.1])
  have hu := ((hh.trans (elevated hi.1).2.1).trans (hk.below hi.1 ha)).trans
    (ranges hk.2.1.1).2.1
  have hx := excluded hk.2.1.1 (height_colored hj) (hu.trans_eq (Q.slack_eq _))
  rw [← Q.slack_eq] at hx
  have he := Rat.cast_le (K := ℝ) |>.mpr ((pair_slack hk.1.1 hk.2.1.1 hk.2.2).trans_eq e)
  unfold θ at hl
  unfold ρ at hx
  linarith only [hl,hx,he,hu,Q.X.height_pos j]

theorem below_all (hi : Q.Near i) (ha : Q.D i = Q.a) (hj : Q.Qualifies i j) :
    Q.z i ≤ Q.b j := by
  rcases hj.1.separate hi.1 ha with h|h
  · exact h
  have hh := (le_add_of_nonneg_left (ranges hj.1.1).1).trans h
  have hl := hj.2
  rcases Q.base_witness i with he|⟨A,hA,e⟩
  · rw [he] at hl
    exact False.elim (not_le.mpr (first_below hi ha hj.1.1 hl) hh)
  rw [←e] at hl
  exact False.elim (not_le.mpr (band_below hi ha hA hj.1.1 hl) hh)

theorem scale_lower (hi : Q.Near i) : Q.z i ≤ Q.scale i := by
  rw [scale]
  push_cast
  by_cases ha : Q.D i = Q.a
  · apply le_max_of_le_right
    rcases Q.block_witness i with he|⟨j,hj,e⟩
    · rw [he]; exact first_lower hi
    rw [←e]
    exact (below_all hi ha hj).trans (ranges hj.1.1).2.1
  apply le_max_of_le_left
  rcases Q.cap_witness i with he|⟨A,hA,e⟩
  · rw [he]; exact first_lower hi
  rw [←e]
  exact (hA.ceiling hi.1 ha).trans (v_lower hA.1)

theorem scale_pos (hi : Q.Near i) : 0 < (Q.scale i:ℝ) :=
  ((elevated hi.1).1.trans_le (elevated hi.1).2.1).trans_le (scale_lower hi)

theorem scale_upper (hi : Q.Near i) : Q.scale i ≤ Q.P.r := by
  obtain ⟨A,hA⟩ := hi.2
  have h := alive.mp hA
  exact ((Q.scale_first _).trans (first_le (scalar_tall h))).trans (propsH h.1).2.2.2

end View
end
end SAP.Quantitative.Saturation
