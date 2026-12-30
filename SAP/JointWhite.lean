/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointOld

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
theorem Drawing.black (hp : p ∈ t) (hq : q ∈ t)
    (hj : p.val.1 ∈ edge P y D a) (hs : q.val.1 ∈ P.S)
    (aq : P.X.Active q.val.1 p.val.2.2)
    (hd : height p ≤ 2*center q) : w p.val.1 = false := by
  have act := (of_decide_eq_true p.property).2.2
  have hn := (mem_filter.mp hs).1
  have hh := (mem_filter.mp (explicit hj)).1
  have he := (F.slot _ hp).control (explicit hj) hn aq
  have hu := R.sides.range _ hn
  have e := F.tiny hq hs
  have hv := F.vis.sub e
  rw [(mem_T (Pins.sub hv)).2.1] at hu
  have ht := hu.trans (Rat.cast_le.mpr he)
  have hc := (band R.fits R.sides hj)
  have hl := R.view.lower _ hv
  change (P.X.height (R.floor q.val.1):ℝ) ≤ inward P.X y a q.val.1 at hl
  have hy := (R.pair _ hv).wide R.fits R.sides R.valid (Pins.sub hv)
  have hx := (R.pair _ hv).within R.fits R.sides (Pins.sub hv) (R.pair _ hv).here
  have he' : (P.X.height p.val.1:ℝ) ≤ 2*center q := by unfold height at hd; exact_mod_cast hd
  have ne : q.val.1 ≠ p.val.1 := by
    intro he
    exact Outer.not_joint hs (he.symm ▸ explicit hj)
  have f := inward_fits R.fits a
  have above := (f.sep _ (sub_near P hn) _ (sub_near P hh) ne
    (P.X.meet_of_active aq act)).resolve_left (by
      intro h; linarith only [h,he',hc.2.1,F.bound hq hs,P.X.height_pos p.val.1])
  apply (F.vis.color _ e).2
  · apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    linarith only [hl,ht,hc.1,P.X.height_pos p.val.1,P.X.height_pos q.val.1]
  · apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    linarith only [above,f.bottom _ (sub_near P hh),hx,hy,P.X.height_pos q.val.1,P.X.height_pos (R.floor q.val.1)]

theorem Drawing.old_extra (hp : p ∈ t) (hq : q ∈ t) (hs : p.val.1 ∉ P.S)
    (hj : q.val.1 ∈ P.S) (aq : (Time.body P.X q.val.1).Has (time tag p)) :
    ¬(beam B P.r w d (F.member _ hp)).Has (center q) := by
  intro hb
  have hh := F.deep tag hp hq aq hs hb
  have hc : Contact.Drawing.inward q ≤ center q := min_le_left _ _
  have hd := hh.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have ha := Outer.active (P := P) (j := q) tag F.clock (F.member _ hp) aq
  rcases F.cases hp with h|h|h|h
  · exact hs (Pins.small (F.vis.sub h))
  · have hw := F.black hp hq h hj ha hd
    rw [beam,ite_eq_right (mt (F.zone_eq hp).mp hs),hw,ite_eq_right Bool.false_ne_true] at hb
    have ne : q ≠ p := by rintro rfl; exact hs hj
    apply F.off tag hp hq aq ne
    refine ⟨le_trans ?_ hb.1,hb.2⟩
    change bot p+Contact.Drawing.radius L ≤ min _ _
    have ht := Contact.Drawing.thick (F.member _ hp)
    exact le_min le_rfl (by linarith only [(F.lower hp h).1,ht,positive p])
  · exact (F.opposite hp hq h hj ha).not_ge hd
  · have ht := (F.added hq (F.tiny hq hj)).2
    unfold center at hd
    unfold top at ht
    linarith only [ht,hd,h,F.geom.gap,positive q]

end SAP.Joint
