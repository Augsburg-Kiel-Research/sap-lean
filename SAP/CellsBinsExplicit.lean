/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsLabels

@[expose] public section

/-! The rounded explicit tasks fit simultaneously, including when a pair leaves no slack. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def edge (j : ι) := (1+θ/2)*Q.h j
variable {Q} {A j k : ι}

theorem bottom_pad (hj : j ∈ Q.F) :
    Padded (Q.u j) ((1-slope)*Q.b j) (Q.bottom j) := by
  obtain ⟨hl,hu,_⟩ := ranges hj
  exact pad_spec (mul_nonneg (by norm_num [slope]) hl)
    ((mul_le_of_le_one_left hl (by norm_num [slope])).trans hu)

theorem bottom_bounds (hj : j ∈ Q.F) :
    δ*Q.u j ≤ Q.bottom j ∧ Q.bottom j ≤ Q.u j ∧ (Q.bottom j:ℝ) + Q.h j ≤ Q.edge j := by
  obtain ⟨hl,hu,hb,hδ⟩ := ranges hj
  have he := (bottom_pad hj).upper
  refine ⟨(le_add_of_nonneg_left (mul_nonneg (by norm_num [slope]) hl)).trans
    (bottom_pad hj).lower,Rat.cast_le (K := ℝ) |>.mp ?_,?_⟩
  · unfold slope δ at he
    linarith only [he,hl,hu]
  · unfold slope δ at he
    unfold δ at hδ
    unfold edge θ
    linarith only [he,hl,hb,hδ,Q.X.height_pos j]

omit [DecidableEq ι] in
theorem edge_le (Q : View ι) (j : ι) : Q.edge j ≤ 2*Q.h j := by
  exact mul_le_mul_of_nonneg_right (by norm_num [θ]) (Q.X.height_pos j).le

theorem simultaneous (hj : j ∈ Q.F) (hk : k ∈ Q.F) (hne : j ≠ k)
    (hm : Q.X.Meet j k) (hle : Q.h j ≤ Q.h k) : Q.edge j ≤ Q.bottom k := by
  have h := separated hj hk hne hm hle
  have hu := (ranges hk).1.trans (ranges hk).2.1
  apply (Q.edge_le _).trans
  apply le_trans _ (bottom_bounds hk).1
  unfold ρ at h
  unfold δ
  linarith only [h,hu]

theorem at_pair (hA : A ∈ Q.H) (hj : j ∈ Q.F) (hp : Q.Pair A j) :
    (Q.bottom j:ℝ) + Q.h j ≤ Q.room A := by
  have hu := Rat.cast_le (K := ℝ) |>.mpr (pair_slack hA hj hp)
  have hv := Rat.cast_le (K := ℝ) |>.mpr (v_at hj hp)
  rw [Rat.cast_sub] at hu hv
  have h₁ := (bottom_pad hj).upper
  have h₂ := (cover_pad hA (paired_major hA hj hp)).upper
  rw [err_eq] at h₂
  unfold slope δ at h₁
  unfold δ at h₂
  rw [room,Rat.cast_sub]
  linarith only [hu,hv,h₁,h₂,(tall_bounds hA).2.1,(tall_bounds hA).2.2,original hj hA hp.1,
    (ranges hj).1]

theorem at_single (hA : A ∈ Q.H) (hj : j ∈ Q.F) (hm : Q.X.Meet j A) (hn : ¬Q.Pair A j) :
    Q.edge j ≤ Q.room A := by
  have hr := (propsH hA).2.2.1
  rcases Q.labels A with h|h|h
  · have hh : Q.h j < (1-fineδ)*Q.r A := lt_of_not_ge fun e => hn ⟨hm,e⟩
    have hu := room_lower hA
    rw [(major_room h).1] at hu
    unfold δ at hu
    unfold fineδ at hh
    unfold edge θ
    linarith only [hu,hh,hr]
  · rw [(minor_room h).2,(minor_room h).1]
    have hu := side_bound hA h
    unfold δ at hu
    apply (Q.edge_le _).trans
    unfold small
    linarith only [hu,hr,original hj hA hm,(ranges hj).1]
  · rw [(plain_room h).2,(plain_room h).1]
    unfold edge θ
    linarith only [normal_short hA h hj hm,Q.X.height_pos j]

theorem explicit (hA : A ∈ Q.H) (hj : j ∈ Q.F) (hm : Q.X.Meet j A) :
    (Q.bottom j:ℝ) + Q.h j ≤ Q.room A := by
  by_cases hp : Q.Pair A j
  · exact at_pair hA hj hp
  exact (bottom_bounds hj).2.2.trans (at_single hA hj hm hp)

theorem top_limit (hj : j ∈ Q.F) : Q.bottom j + Q.X.height j ≤ Q.P.r := by
  obtain ⟨A,hA,hp,e⟩ := u_witness hj
  have h := (bottom_bounds hj).2.1.trans_eq e.symm
  exact (le_sub_iff_add_le.mp h).trans (propsH hA).2.2.2

end View
end
end SAP.Quantitative.Saturation
