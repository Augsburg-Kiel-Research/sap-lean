/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsTrace

@[expose] public section

/-! When the ceiling is narrow and the lower floor interval is obstructed, the higher floor interval is free. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def Narrow (i : ι) := (Q.cap i:ℝ) < δ*Q.scale i/32
def Obstructs (i j : ι) := Q.Sees i j ∧ (Q.bottom j:ℝ) < δ*Q.scale i/4 ∧
  δ*Q.scale i/8 < Q.edge j

variable {Q} {A i j k : ι}

theorem narrow_cap (hi : Q.Near i) (hn : Q.Narrow i) :
    Q.cap i < Q.scale i ∧ Q.block i = Q.scale i := by
  have hh : Q.cap i < Q.scale i := by
    apply Rat.cast_lt (K := ℝ) |>.mp
    unfold Narrow δ at hn
    linarith only [hn,scale_pos hi]
  have hl : Q.cap i ≤ Q.block i := le_of_not_gt fun h =>
    (not_lt.mpr (max_eq_left h.le).le) hh
  exact ⟨hh,(max_eq_right hl).symm⟩

theorem obstruction (hi : Q.Near i) (hn : Q.Narrow i) (hj : Q.Obstructs i j) :
    Q.u j < Q.scale i ∧ δ*Q.scale i/16 < Q.h j ∧ Q.h j < (1-θ)*Q.base i := by
  have hv : Q.u j < Q.scale i := by
    apply Rat.cast_lt (K := ℝ) |>.mp
    have he := (bottom_bounds hj.1.1).1.trans_lt hj.2.1
    unfold δ at he
    linarith only [he,scale_pos hi]
  refine ⟨hv,by linarith only [hj.2.2,Q.edge_le j],lt_of_not_ge fun h => ?_⟩
  have hh := block_le (show Q.Qualifies i j from ⟨hj.1,h⟩)
  rw [(narrow_cap hi hn).2] at hh
  exact not_lt.mpr hh hv

theorem scale_eq (hr : 2*Q.P.r < Q.X.capacity) (hi : Q.Near i) (hn : Q.Narrow i)
    (hj : Q.Obstructs i j) : Q.scale i = Q.first i := by
  obtain ⟨hc,he⟩ := narrow_cap hi hn
  obtain ⟨hl,hu,hh⟩ := obstruction hi hn hj
  apply eq_of_le_of_not_lt (Q.scale_first _)
  intro h
  obtain ⟨A,hA,hv⟩ := (Q.cap_witness i).resolve_left (hc.trans h).ne
  obtain ⟨k,hk,hk'⟩ := (Q.block_witness i).resolve_left (he.trans_lt h).ne
  have hkj := hh.trans_le hk.2
  have hjs : (Q.v A:ℝ) < Q.h j := by
    rw [hv]
    unfold Narrow δ at hn
    unfold δ at hu
    linarith only [hn,hu,scale_pos hi]
  have h₁ : Q.Large i A j := ⟨hj.1,hl.trans h,hjs⟩
  have h₂ : Q.Large i A k := ⟨hk.1,hk'.trans_lt (he.trans_lt h),hjs.trans hkj⟩
  have hm := overlap hr hA (hv.trans_lt (hc.trans h)) h₁ h₂
  have ne : j ≠ k := fun he => not_lt.mpr (le_of_eq (congrArg Q.h he.symm)) hkj
  have hs := separated hj.1.1 hk.1.1 ne hm hkj.le
  rw [hk',he] at hs
  unfold ρ at hs
  unfold δ at hu
  linarith only [hu,hs,scale_pos hi]

theorem far_floor (hr : 2*Q.P.r < Q.X.capacity) (hi : Q.Near i) (hn : Q.Narrow i)
    (hj : Q.Obstructs i j) (hk : Q.Sees i k) :
    (1-θ/6)*Q.base i ≤ Q.bottom k ∨ Q.edge k ≤ (1-θ/3)*Q.base i := by
  have h := scale_eq hr hi hn hj
  have hb : (Q.base i:ℝ) ≤ Q.scale i := Rat.cast_le.mpr ((Q.base_first i).trans_eq h.symm)
  obtain ⟨_,hu,hh⟩ := obstruction hi hn hj
  by_cases hq : (1-θ)*Q.base i ≤ Q.h k
  · left
    have hv := block_le (show Q.Qualifies i k from ⟨hk,hq⟩)
    rw [(narrow_cap hi hn).2] at hv
    have he : Q.h j ≤ Q.u k := by
      unfold θ at hh
      linarith only [hb,hh,Q.X.height_pos j,Rat.cast_le (K := ℝ) |>.mpr hv]
    have hs := excluded hk.1 (height_colored hj.1.1) (he.trans_eq (Q.slack_eq _))
    rw [←Q.slack_eq] at hs
    apply le_trans _ (bottom_bounds hk.1).1
    unfold ρ at hs
    unfold δ at hu ⊢
    unfold θ at hh ⊢
    linarith only [hs,hb,hu,hh,Q.X.height_pos j]
  right
  unfold edge θ
  unfold θ at hq
  linarith only [hq,Q.X.height_pos k]

end View
end
end SAP.Quantitative.Saturation
