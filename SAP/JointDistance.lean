/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointObstruction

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
theorem Drawing.center_floor (hp : p ∈ t) (hs : p.val.1 ∈ P.S) :
    inward P.X y a p.val.1 ≤ (center p:ℝ) + B*P.X.height p.val.1 := by
  have he := F.vis.sub (F.tiny hp hs)
  have hc := (R.pair _ he).within R.fits R.sides (Pins.sub he) (R.pair _ he).here
  have hh := Rat.cast_le (K := ℝ) |>.mpr (F.hold p hp hs)
  unfold center height
  push_cast
  linarith only [hh,hc,P.X.height_pos p.val.1]

theorem Drawing.extra_extra (hp : p ∈ t) (hq : q ∈ t) (hv : v ∈ t)
    (hs : p.val.1 ∈ P.S) (hj : q.val.1 ∈ P.S) (hk : v.val.1 ∈ P.S)
    (aq : (Time.body P.X q.val.1).Has (time tag p))
    (av : (Time.body P.X v.val.1).Has (time tag p))
    (hb : (beam B P.r w d (F.member _ hp)).Has (center q)) :
    height v ≤ spread B * height q ∧ center v ≤ center q + spread B * height q := by
  have act := Outer.active (P := P) (j := q) tag F.clock (F.member _ hp) aq
  have act' := Outer.active (P := P) (j := v) tag F.clock (F.member _ hp) av
  obtain ⟨hl,hh⟩ := F.route hp hq hs hj act hb
  rw [(F.slot _ hp).1 hs] at act'
  have he := F.vis.sub (F.tiny hp hs)
  have hv' := F.vis.sub (F.tiny hv hk)
  have hu := R.view.upper _ he _ hv' act'
  have hw := R.view.load he hv' act'
  have hd := F.center_floor hq hj
  have hc := F.bound hv hk
  unfold height at hh
  have hB : 0 < (B:ℝ) := zero_lt_one.trans_le R.view.unit
  have hg := mul_le_mul_of_nonneg_left hh hB.le
  have hx := mul_pos hB (P.X.height_pos q.val.1)
  have hf := mul_le_mul_of_nonneg_left (R.view.unit) hx.le
  constructor
  · apply Rat.cast_le (K := ℝ) |>.mp
    unfold spread height
    push_cast
    linarith only [hg,hx,hf,hw]
  · apply Rat.cast_le (K := ℝ) |>.mp
    unfold spread height
    push_cast
    linarith only [hg,hx,hf,hl,hd,hc,hu]

end SAP.Joint
