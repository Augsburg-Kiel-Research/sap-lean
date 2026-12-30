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

omit [Fintype ι] in
theorem Drawing.within (hp : p ∈ t) (hs : p.val.1 ∈ P.S)
    (hb : (beam B P.r w d (F.member _ hp)).Has (center q)) :
    2*B*height p ≤ center q ∧ center q ≤ P.r := by
  obtain ⟨hl,hu⟩ := F.added hp (F.tiny hp hs)
  rw [beam,ite_eq_left ((F.zone_eq hp).mpr hs)] at hb
  have hr := Contact.Drawing.radius_pos L
  cases d
  · have hh : min (2*B*height p) (bot p+Contact.Drawing.radius L) ≤ center q := hb.1
    have hh' : center q ≤ top p-Contact.Drawing.radius L := hb.2
    exact ⟨le_trans (le_min le_rfl (by linarith)) hh,by linarith⟩
  · have hh : bot p+Contact.Drawing.radius L ≤ center q := hb.1
    have hh' : center q ≤ max P.r (top p-Contact.Drawing.radius L) := hb.2
    exact ⟨by linarith,hh'.trans (max_le le_rfl (by linarith))⟩

omit [Fintype ι] in
theorem Drawing.pin (hp : p ∈ t) (hs : p.val.1 ∈ P.S) (hj : q.val.1 ∈ P.J)
    (ha : P.X.Active q.val.1 p.val.2.2) : (height q:ℝ) ≤
      (P.X.height (R.floor p.val.1):ℝ) + B*P.X.height p.val.1 := by
  have h := R.pair _ (F.vis.sub (F.tiny hp hs))
  rw [(F.slot _ hp).1 hs] at ha
  have hn := (mem_filter.mp hj).1
  have he := (Classes.room_bounds R.fits hn).1.trans
    (P.minimum (mem_filter.mpr ⟨h.full,P.X.meet_of_active ha h.large⟩))
  have hl := Rat.cast_le (K := ℝ) |>.mpr h.slack
  rw [Rat.cast_sub,Rat.cast_mul] at hl
  unfold height
  linarith only [Rat.cast_le (K := ℝ) |>.mpr he,hl]

omit [Fintype ι] in
theorem Drawing.same_pin (hp : p ∈ t) (hq : q ∈ t) (hs : p.val.1 ∈ P.S)
    (hj : q.val.1 ∈ edge P y D a) (ha : P.X.Active q.val.1 p.val.2.2)
    (hl : 2*B*height p ≤ center q) : q.val.1 = R.floor p.val.1 := by
  by_contra ne
  have he := F.vis.sub (F.tiny hp hs)
  have h := R.pair _ he
  rw [(F.slot _ hp).1 hs] at ha
  have hn := (mem_filter.mp (explicit hj)).1
  have hf := (mem_filter.mp h.explicit).1
  have f := inward_fits R.fits a
  have hb := (h.base R.fits R.sides R.valid (Pins.sub he)).2
  have ht := h.wide R.fits R.sides R.valid (Pins.sub he)
  have hv : 0 < (B:ℝ)*P.X.height p.val.1 :=
    mul_pos (Rat.cast_pos.mpr (zero_lt_one.trans_le R.valid.unit)) (P.X.height_pos _)
  have hu := R.sides.access _ hn _ (mem_filter.mpr ⟨h.full,P.X.meet_of_active ha h.large⟩)
  rw [(upper_spec hj).2] at hu
  have hu' : inward P.X y a q.val.1 + P.X.height q.val.1 ≤ inward P.X y a (R.tall p.val.1) := hu
  have hh := f.top _ (Classes.mem_tall h.full).1
  have hx := Rat.cast_le (K := ℝ) |>.mpr h.slack
  rw [Classes.residual,Rat.cast_sub,Rat.cast_sub,Rat.cast_mul] at hx
  rcases f.sep _ (sub_near P hn) _ (sub_near P hf) ne (P.X.meet_of_active ha h.small) with e|e
  · have hl' := Rat.cast_le (K := ℝ) |>.mpr hl
    unfold center height at hl'
    push_cast at hl'
    linarith only [e,hb,hl',hv,F.low _ hq (mem_union_left _ hj),P.X.height_pos q.val.1]
  · linarith only [e,f.bottom _ (sub_near P hf),ht,hv,hx,hu',hh,(band R.fits R.sides hj).2.1]

end SAP.Joint
