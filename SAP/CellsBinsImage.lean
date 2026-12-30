/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsReach

@[expose] public section

/-! The lower-endpoint image has relative slack at every constraint. The slack pays for both ends of a whole cell. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def location (i : ι) := map Q.P Q.y Q.D Q.a Q.c (Q.D i) (Q.b i)
def margin (i : ι) := δ*Q.b i/4
def available (d : Bool) (A : ι) : ℚ := if d = Q.a then Q.room A else Q.cover A

variable {Q} {A i j : ι}

theorem image_bounds (hi : i ∈ Q.S) :
    Q.z i / 3 ≤ Q.location i ∧ Q.location i ≤ 2*Q.z i ∧
    Q.z i/2^158 ≤ Q.margin i := by
  obtain ⟨hl,hu⟩ := floor_bounds (P := Q.P) (y := Q.y) (D := Q.D) (a := Q.a)
    (c := Q.c) (Q.D i) (elevated hi).1.le
  rw [err_eq] at hl
  unfold slope at hu
  obtain ⟨h0,h1,h2⟩ := elevated hi
  unfold location margin δ
  constructor
  · linarith only [hl,h2,h0]
  exact ⟨by linarith only [hu,h1,h0],by linarith only [h2,h0]⟩

theorem floor_image (hi : i ∈ Q.S) (ha : Q.D i = Q.a) (h : Q.Touch i A) :
    Q.location i + Q.margin i ≤ Q.room A := by
  unfold location map
  rw [ite_eq_left ha]
  have hb := (elevated hi).1
  have he := (elevated hi).2.1.trans (h.floor hi ha)
  have ht := (elevated hi).2.1.trans (h.total hi)
  have hw := room_lower h.1
  by_cases hc : Q.c.painted (Q.b i)
  · apply le_trans (add_le_add (shape_upper hb.le) le_rfl)
    unfold margin δ slope
    rcases Q.labels A with hs|hs|hs
    · rw [(major_room hs).1] at hw
      unfold δ at hw
      linarith only [hb,hw,h.painted hi ha hc]
    · rw [(minor_room hs).2,(minor_room hs).1]
      have hm := he.trans (side_bound h.1 hs)
      unfold δ at hm
      unfold small
      linarith only [hm,hb]
    · rw [(plain_room hs).2,(plain_room hs).1]
      have hh := no_width h.1 hs hc (he.trans (normal_upper h.1))
      change Q.b i < 99/100*Q.normal A at hh
      linarith only [hb,hh]
  rw [unpainted hb.le hc]
  unfold margin slope δ
  rcases Q.labels A with hs|hs|hs
  · rw [(major_room hs).1] at hw
    unfold δ at hw
    linarith only [hw,ht,hb]
  · rw [(minor_room hs).2,(minor_room hs).1]
    have hm := he.trans (side_bound h.1 hs)
    unfold δ at hm
    unfold small
    linarith only [hm,hb]
  · rw [(plain_room hs).2,(plain_room hs).1]
    have hh := (normal_spec h.1).old
    unfold δ at hh
    linarith only [he,hh,hb]

theorem ceiling_image (hi : i ∈ Q.S) (ha : Q.D i ≠ Q.a) (h : Q.Touch i A) :
    Q.location i + Q.margin i ≤ Q.cover A := by
  unfold location map
  rw [ite_eq_right ha,err_eq]
  have hb := (elevated hi).1
  have he := (elevated hi).2.1.trans (h.ceiling hi ha)
  have ht := (elevated hi).2.1.trans (h.total hi)
  have hw := Q.room_sum A
  unfold margin δ
  rcases Q.labels A with hs|hs|hs
  · have hh := (cover_pad h.1 hs).lower
    rw [err_eq] at hh
    unfold δ at hh
    linarith only [he,hh,hb,v_lower h.1]
  · rw [(minor_room hs).2,(minor_room hs).1] at hw
    unfold small at hw
    linarith only [ht,hw,hb]
  rw [(plain_room hs).2,(plain_room hs).1] at hw
  rcases (normal_spec h.1).new with hh|hh
  · linarith only [he,hb,hw,hh,(tall_bounds h.1).2.2]
  · unfold small at hh
    linarith only [ht,hb,hw,hh]

theorem touch_image (hi : i ∈ Q.S) (h : Q.Touch i A) :
    Q.location i + Q.margin i ≤ Q.available (Q.D i) A := by
  unfold available
  split
  · exact floor_image hi ‹_› h
  · exact ceiling_image hi ‹_› h

theorem under_image (hi : i ∈ Q.S) (ha : Q.D i = Q.a) (hj : j ∈ Q.F) (he : Q.z i ≤ Q.b j) :
    Q.location i + Q.margin i ≤ Q.bottom j := by
  unfold location map
  rw [ite_eq_left ha]
  have hb := (elevated hi).1
  have ht := (elevated hi).2.1.trans he
  have hu := (ranges hj).2.1
  by_cases hc : Q.c.painted (Q.b i)
  · have hs := excluded hj hc ((ht.trans hu).trans_eq (Q.slack_eq _))
    rw [← Q.slack_eq] at hs
    apply le_trans (add_le_add (shape_upper hb.le) le_rfl)
    apply le_trans _ (bottom_bounds hj).1
    unfold ρ at hs
    unfold margin slope δ
    linarith only [hs,hb]
  rw [unpainted hb.le hc]
  apply le_trans _ (bottom_pad hj).lower
  unfold margin slope δ
  linarith only [hb,ht,hu]

theorem over_image (hi : i ∈ Q.S) (ha : Q.D i = Q.a) (hj : j ∈ Q.F) (he : Q.z j ≤ Q.b i) :
    Q.edge j ≤ Q.location i - Q.margin i := by
  unfold location map
  rw [ite_eq_left ha,le_sub_iff_add_le]
  have ht := (le_add_of_nonneg_left (ranges hj).1).trans he
  apply le_trans _ (above hj ht)
  rw [err_eq]
  unfold margin slope δ edge θ
  linarith only [ht,(elevated hi).1]

theorem avoid_image (hi : i ∈ Q.S) (ha : Q.D i = Q.a) (h : Q.Sees i j) :
    Q.location i + Q.margin i ≤ Q.bottom j ∨ Q.edge j ≤ Q.location i - Q.margin i :=
  (h.separate hi ha).imp (under_image hi ha h.1) (over_image hi ha h.1)

end View
end
end SAP.Quantitative.Saturation
