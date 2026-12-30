/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointMeasures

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

theorem Drawing.old_old (hp : p ∈ t) (hq : q ∈ t)
    (hs : p.val.1 ∉ P.S) (hj : q.val.1 ∈ P.J) (hk : v.val.1 ∈ P.J)
    (big : 16*height q < height v)
    (aq : (Time.body P.X q.val.1).Has (time tag p))
    (av : (Time.body P.X v.val.1).Has (time tag p)) :
    ¬(beam B P.r w d (F.member _ hp)).Has (center q) := by
  intro hb
  have hh := F.deep tag hp hq aq hs hb
  have hh' := F.outer hq hj
  have hu (e : p.val.1 ∈ P.J) : False := by
    have act := Outer.active (P := P) (j := v) tag F.clock (F.member _ hp) av
    have hn := (mem_filter.mp hk).1
    have hr := (Classes.room_bounds R.fits hn).1.trans
      ((F.slot _ hp).control e hn act)
    change height v ≤ P.room p.val.1 at hr
    linarith only [hr,F.width hp e,big,hh,hh'.1,positive p]
  rcases F.cases hp with h|h|h|h
  · exact hs (Pins.small (F.vis.sub h))
  · exact hu (explicit h)
  · exact hu (explicit h)
  · linarith only [hh,hh'.2,h,F.geom.gap]

omit [Fintype ι] in
theorem Drawing.opposite (hp : p ∈ t) (hq : q ∈ t)
    (hj : p.val.1 ∈ edge P y D (!a)) (hs : q.val.1 ∈ P.S)
    (aq : P.X.Active q.val.1 p.val.2.2) : 2*center q < height p := by
  obtain ⟨A,hA,hmin,ha⟩ := (F.slot _ hp).2 (explicit hj)
  have he := R.sides.access _ (mem_filter.mp (explicit hj)).1 _ hA
  rw [(upper_spec hj).2] at he
  have hn := (inward_fits R.fits (!a)).bottom _ (sub_near P (upper_spec hj).1)
  have hu := R.sides.access _ (mem_filter.mp hs).1 A
    (mem_filter.mpr ⟨(mem_filter.mp hA).1,P.X.meet_of_active aq ha⟩)
  rw [(mem_T (Pins.sub (F.vis.sub (F.tiny hq hs)))).2.1] at hu
  have hr := widths P y a A
  rw [hmin] at hr
  apply Rat.cast_lt (K := ℝ) |>.mp
  unfold height
  push_cast
  linarith only [F.bound hq hs,hu,he,hn,hr,(band R.fits R.sides hj).1,P.X.height_pos p.val.1]

end SAP.Joint
