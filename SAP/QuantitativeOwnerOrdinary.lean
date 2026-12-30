/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerWidths

@[expose] public section

/-!
Ordinary ceiling tasks have a free low interval at their original edge.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}

theorem ceiling_limit (hi : i ∈ Q.side (!Q.a)) (ha : A ∈ Q.H)
    (hm : Q.X.Meet i A) : (1-1/2^37)*Q.s i ≤ Q.v U.G A := by
  rcases Q.v_witness U.G A with he|⟨j,hj,hp,he⟩
  · rw [he]
    exact (mul_le_of_le_one_left (Data.boundsS (Data.side_in hi)).1.le (by norm_num)).trans
      (Data.s_upper ha hm)
  rw [← he]
  have hx := Data.access (Data.propsS (Data.side_in hi)).2.1 ha hm
  have hg := Data.propsF (U.floor_sub hj)
  have hy := Data.access (Data.propsJ hg.1).2.1 ha hp.1
  rw [Data.side_dir hi] at hx
  rw [hg.2] at hy
  have hr : Q.room Q.a A + Q.room (!Q.a) A = Q.r A := widths Q.P Q.y Q.a A
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  unfold Data.z at hx hy
  linarith only [hx,hy,hr,(Data.ranges hg.1).1,(Data.propsS (Data.side_in hi)).2.2.2.2,
    Q.X.height_pos i]

theorem ceiling (hi : i ∈ Q.side (!Q.a)) :
    let w := Q.M U.G i
    (1-1/2^37)*Q.s i ≤ w ∧ U.Free i (!Q.a) (w/100) (w/50) := by
  have h₀ := (Data.boundsS (Data.side_in hi)).1
  have he := Q.M_le U.G i
  constructor
  · rcases Q.M_witness U.G i with hh|⟨A,j,⟨hA,hj,hm,_,hp⟩,hh⟩
    · exact (mul_le_of_le_one_left h₀.le (by norm_num)).trans_eq hh.symm
    exact ((U.ceiling_limit hi hA hm).trans (Data.v_at hj hp)).trans_eq hh
  apply U.free_ceiling
  intro A ha hm
  have hr := (Data.propsH ha).2.2.1
  rw [U.ceil_width]
  by_cases hh : Q.major A
  · rw [U.main_major hh,sub_sub_cancel]
    have hu := original_small hi ha hm ((Data.opposite ha hh).trans
      (mul_le_mul_of_nonneg_right fraction_le (Rat.cast_nonneg.mpr hr.le)))
    refine le_trans (le_min ?_ ?_) (U.roof A ha).1
    · linarith only [he,h₀,U.ceiling_limit hi ha hm,
        mul_le_mul_of_nonneg_right U.scale.1 (Data.v_nonneg U.floor_sub ha)]
    · unfold κ; linarith only [he,hu,hr]
  rw [U.main_minor hh]
  linarith only [he,hr,Data.s_upper ha hm,mul_le_mul_of_nonneg_right U.scale.2 hr.le]

end Layout
end
end SAP.Quantitative.Owner
