/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointPinsBound

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

variable (F : Drawing R U d w t L)

open Contact
open Contact.Drawing (positive middle vertical time)
variable {v : Place P.X} [Fintype ι] (tag : ι ↪ Fin (Fintype.card ι))

include F

omit [Fintype ι] in
theorem Drawing.route (hp : p ∈ t) (hq : q ∈ t)
    (hs : p.val.1 ∈ P.S) (hj : q.val.1 ∈ P.S)
    (ha : P.X.Active q.val.1 p.val.2.2)
    (hb : (beam B P.r w d (F.member _ hp)).Has (center q)) :
    R.view.base p.val.1 ≤ inward P.X y a q.val.1 ∧
    (height p:ℝ) ≤ 4*B*height q := by
  have he := F.tiny hp hs
  have hi := F.tiny hq hj
  have ep := F.vis.sub he
  have eq := F.vis.sub hi
  have ac := (of_decide_eq_true p.property).2.2
  have hm := P.X.meet_of_active ac ha
  have hm' := P.X.meet_of_active ha ac
  have act : P.X.Active q.val.1 (R.view.t p.val.1) := by
    change P.X.Active q.val.1 (P.X.start (R.slot p.val.1))
    rwa [← (F.slot _ hp).1 hs]
  have low : R.view.base p.val.1 ≤ inward P.X y a q.val.1 := by
    rcases R.view.split _ ep _ eq act with h|h
    · have h' := Rat.cast_le (K := ℝ) |>.mpr (F.within hp hs hb).1
      unfold height at h'
      push_cast at h'
      have hB := mul_pos (Rat.cast_pos (K := ℝ) |>.mpr (zero_lt_one.trans_le R.valid.unit))
        (P.X.height_pos p.val.1)
      linarith only [h,h',hB,F.bound hq hj]
    · exact h
  refine ⟨low,?_⟩
  by_contra! h
  have ne : p.val.1 ≠ q.val.1 := by
    intro e
    unfold height at h
    rw [e] at h
    linarith only [h,P.X.height_pos q.val.1,le_mul_of_one_le_left (P.X.height_pos q.val.1).le R.view.unit]
  apply F.vis.unobstructed _ he _ hi
  refine ⟨⟨act,low,h⟩,?_⟩
  rw [beam,ite_eq_left ((F.zone_eq hp).mpr hs)] at hb
  have hr := Contact.Drawing.radius_pos L
  have hh := positive q
  have sep := R.view.fits.sep _ ep _ eq ne hm
  change if d then inward P.X y a p.val.1 + P.X.height p.val.1 ≤ inward P.X y a q.val.1
    else inward P.X y a q.val.1 + P.X.height q.val.1 ≤ inward P.X y a p.val.1
  cases d
  · have hh' : center q ≤ top p-Contact.Drawing.radius L := hb.2
    exact sep.resolve_left (by
      intro e
      have u := F.order _ hp _ hq hs hj hm e
      unfold center at hh'
      linarith only [hh',u,hh,hr])
  · have hh' : bot p+Contact.Drawing.radius L ≤ center q := hb.1
    exact sep.resolve_right (by
      intro e
      have u := F.order _ hq _ hp hj hs hm' e
      unfold center at hh'
      unfold top at u
      linarith only [hh',u,hh,hr])

end SAP.Joint
