/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointFamily
public import SAP.OuterOld
public import SAP.OuterBill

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
variable {v : Place P.X}

def spread (B : ℚ) := 16*B^2

variable [Fintype ι]

def screen (P : Classes ι) (D : ι → Bool) (B : ℚ) (t : Finset (Place P.X)) :
    Screen (Place P.X) where
  small := t
  time p := Time.body P.X p.val.1
  ctr := center
  related p q :=
    (p.val.1 ∈ P.J ∧ q.val.1 ∈ P.J ∧ D p.val.1 = D q.val.1 ∧ 16 * height p < height q) ∨
    (p.val.1 ∈ P.S ∧ q.val.1 ∈ P.S ∧
      (spread B * height p < height q ∨ center p + spread B * height p < center q))

include F
omit [Fintype ι] in
theorem Drawing.bound (hp : p ∈ t) (hs : p.val.1 ∈ P.S) :
    (center p:ℝ) ≤ inward P.X y a p.val.1 + P.X.height p.val.1 := by
  have hh := F.low p hp (mem_union_right _ (F.tiny hp hs))
  unfold center height
  push_cast
  linarith only [hh,P.X.height_pos p.val.1]

omit [Fintype ι] in
theorem Drawing.outer (hp : p ∈ t) (hj : p.val.1 ∈ P.J) :
    4 * Contact.Drawing.inward p < 3*height p ∧ Contact.Drawing.inward p ≤ P.r := by
  rcases F.cases hp with h|h|h|h
  · exact (Outer.not_joint (Pins.small (F.vis.sub h)) hj).elim
  · obtain ⟨hl,hu⟩ := F.lower hp h
    have hc : Contact.Drawing.inward p ≤ center p := min_le_left _ _
    unfold center at hc; unfold top at hu
    constructor <;> linarith only [hc,hl,hu,positive p]
  · obtain ⟨hl,hu⟩ := F.upper hp h
    have hc : Contact.Drawing.inward p ≤ P.X.capacity-center p := min_le_right _ _
    unfold center at hc; unfold top at hl
    constructor <;> linarith only [hc,hl,hu,positive p]
  · exact (small_excludes (mem_filter.mp hj).1 h).elim

omit [Fintype ι] in
theorem Drawing.width (hp : p ∈ t) (hj : p.val.1 ∈ P.J) :
    P.room p.val.1 ≤ 101/100*height p := by
  have he := (band R.fits R.sides (F.old hp hj)).1
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  exact he

omit [Fintype ι] in
theorem Drawing.full (hp : p ∈ t) (hs : p.val.1 ∉ P.S)
    (hb : (beam B P.r w d (F.member _ hp)).Has (center q)) :
    (Outer.full L p (F.member _ hp)).Has (center q) := by
  rw [beam,ite_eq_right (mt (F.zone_eq hp).mp hs)] at hb
  split at hb
  · exact hb
  · exact ⟨hb.1,hb.2.trans (le_max_right _ _)⟩

variable (tag : ι ↪ Fin (Fintype.card ι))

theorem Drawing.off (hp : p ∈ t) (hq : q ∈ t)
    (act : (Time.body P.X q.val.1).Has (time tag p)) (ne : q ≠ p) :
    ¬(vertical L p (F.member _ hp)).Has (center q) := fun hz =>
  Contact.Drawing.clear (F.member _ hq) (F.member _ hp)
    (F.legal _ hq _ hp ne) ⟨act,middle _⟩
      ⟨Contact.Drawing.private_slot tag (F.clock _ (F.member _ hp)),hz⟩

theorem Drawing.deep (hp : p ∈ t) (hq : q ∈ t)
    (act : (Time.body P.X q.val.1).Has (time tag p)) (hs : p.val.1 ∉ P.S)
    (hb : (beam B P.r w d (F.member _ hp)).Has (center q)) :
    height p ≤ 2*Contact.Drawing.inward q := by
  by_cases ne : q = p
  · subst q; exact Contact.Drawing.inward_floor p
  have no := F.off tag hp hq act ne
  have hh := F.full hp hs hb
  have he := Contact.Drawing.ceiling p
  unfold top at he
  have lo : height p/2 ≤ center q := by
    rcases min_le_iff.mp hh.1 with h|h
    · have h' : (vertical L p (F.member _ hp)).hi < center q := lt_of_not_ge fun e => no ⟨h,e⟩
      exact le_trans (by unfold center; linarith [Contact.Drawing.floor p] : height p/2 ≤ center p)
        ((middle _).2.trans h'.le)
    · exact h
  have hi : height p/2 ≤ P.X.capacity-center q := by
    rcases le_max_iff.mp hh.2 with h|h
    · linarith
    have h' : center q < (vertical L p (F.member _ hp)).lo := lt_of_not_ge fun e => no ⟨e,h⟩
    have e := h'.le.trans (middle _).1
    unfold center at e ⊢
    linarith
  linarith only [show height p/2 ≤ Contact.Drawing.inward q from le_min lo hi]

end SAP.Joint
