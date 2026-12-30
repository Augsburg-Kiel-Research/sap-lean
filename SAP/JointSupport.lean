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

theorem Drawing.extra_old (hp : p ∈ t) (hq : q ∈ t)
    (hs : p.val.1 ∈ P.S) (hj : q.val.1 ∈ P.J) (hk : v.val.1 ∈ P.J)
    (big : 16*height q < height v)
    (aq : (Time.body P.X q.val.1).Has (time tag p))
    (av : (Time.body P.X v.val.1).Has (time tag p)) :
    ¬(beam B P.r w d (F.member _ hp)).Has (center q) := by
  intro hb
  obtain ⟨hl,hu⟩ := F.within hp hs hb
  have act := Outer.active (P := P) (j := q) tag F.clock (F.member _ hp) aq
  have act' := Outer.active (P := P) (j := v) tag F.clock (F.member _ hp) av
  rcases F.cases hq with h|h|h|h
  · exact Outer.not_joint (Pins.small (F.vis.sub h)) hj
  · have he := F.same_pin hp hq hs h act hl
    have hh := F.pin hp hs hk act'
    have hi := F.vis.sub (F.tiny hp hs)
    have hw := (R.pair _ hi).wide R.fits R.sides R.valid (Pins.sub hi)
    have hq' := Rat.cast_lt (K := ℝ) |>.mpr big
    rw [Rat.cast_mul,Rat.cast_ofNat,show height q = P.X.height (R.floor p.val.1) from
      congrArg P.X.height he] at hq'
    linarith only [hh,hw,hq',P.X.height_pos (R.floor p.val.1)]
  · unfold center at hu
    linarith only [hu,(F.upper hq h).2,positive q,F.geom.room]
  · exact small_excludes (mem_filter.mp hj).1 h

end SAP.Joint
