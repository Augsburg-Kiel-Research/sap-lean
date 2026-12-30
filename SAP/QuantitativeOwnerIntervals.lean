/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerEasy

@[expose] public section

/-!
The request intervals in the raised layout, including both classes of requests that need no increase.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}

theorem Fall.free (h : E.Fall i) :
    E.layout.Free i Q.a (E.w i/50) (8/100*E.w i) := by
  have hc := Data.hard_case h.1
  have he : E.w i ≤ Q.s i := Q.M_le _ _
  apply E.layout.free_floor hc.side
  · unfold κ
    linarith only [he,(Data.boundsS hc.small).1]
  intro j hj hm
  rcases le_or_gt (β*Q.M (Q.selected c) i) (Q.h j) with hh|hh
  · left
    exact (mul_le_mul_of_nonneg_left (h.release hj hm hh) (by norm_num : (0:ℚ) ≤ 8/100)).trans
      (E.layout.fall_low hj)
  right
  unfold Layout.edge
  unfold β at hh
  linarith only [hh,E.w_mono i,hc.pos]

theorem Rise.free (h : E.Rise i) (hw : E.w i ≤ κ*Q.s i/3) :
    E.layout.Free i (!Q.a) (E.w i/50) (8/100*E.w i) := by
  apply E.layout.free_ceiling
  intro A ha hm
  have hh := h.release ha hm
  rw [min_eq_left hw] at hh
  apply E.layout.above_tall ha (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 8/100))
  change 8/100*E.w i ≤ _
  unfold κ at hw ⊢
  linarith only [hw,Data.s_upper ha hm,(Data.propsH ha).2.2.1]

theorem Rise.capped (h : E.Rise i) (hw : κ*Q.s i/3 ≤ E.w i) :
    E.layout.Free i (!Q.a) (κ*Q.s i/100) (κ*Q.s i/40) := by
  apply E.layout.free_ceiling
  intro A ha hm
  have hh := h.release ha hm
  rw [min_eq_right hw] at hh
  apply E.layout.above_tall ha
  · change _ ≤ 8/100 * Q.v E.kept A
    unfold κ at hh ⊢
    linarith only [hh,(Data.boundsS (Data.hard_case h.1).small).1]
  unfold κ
  linarith only [Data.s_upper ha hm,(Data.propsH ha).2.2.1]

theorem Fall.significant (h : E.Fall i) (hh : E.Large i) :
    E.layout.Free i Q.a (8/100*E.target i) (92/100*E.target i) := by
  have hc := Data.hard_case h.1
  have ht := E.bounds hc.small
  apply E.layout.free_floor hc.side
  · unfold κ
    have hu : E.w i ≤ Q.s i := Q.M_le _ _
    linarith only [ht.2.2.1,hu,ht.1]
  intro j hj hm
  rcases le_or_gt (E.target i/200) (Q.h j) with he|he
  · exact .inl (Floor.raised ⟨h,hh,hm,he⟩)
  right
  unfold Layout.edge
  linarith only [he,ht.1]

theorem Rise.significant (h : E.Rise i) (hh : E.Large i) :
    E.layout.Free i (!Q.a) (8/100*E.target i) (92/100*E.target i) := by
  have ht := E.bounds (Data.hard_case h.1).small
  apply E.layout.free_ceiling
  intro A ha hm
  rw [E.layout.ceil_width]
  by_cases hg : Q.major A
  · rw [E.layout.main_major hg,sub_sub_cancel]
    exact Ceiling.raised ⟨h,hh,hm⟩
  rw [E.layout.main_minor hg]
  change _ ≤ Q.r A - 8/100*Q.r A
  have hu : E.w i ≤ Q.s i := Q.M_le _ _
  linarith only [ht.2.2.1,hu,Data.s_upper ha hm]

end Event
end
end SAP.Quantitative.Owner
