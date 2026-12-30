/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointSelected
public import SAP.JointIdent
public import SAP.JointVertical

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

include F

theorem Drawing.cases (hp : p ∈ t) :
    p.val.1 ∈ U ∨ p.val.1 ∈ edge P y D a ∨ p.val.1 ∈ edge P y D (!a) ∨ P.d ≤ height p := by
  rcases F.task p hp with h|h
  · rcases mem_union.mp h with e|e
    · exact .inr (.inl e)
    · exact .inl e
  · exact .inr (.inr h)

theorem Drawing.tiny (hp : p ∈ t) (hs : p.val.1 ∈ P.S) : p.val.1 ∈ U := by
  rcases F.cases hp with h|h|h|h
  · exact h
  · exact (Outer.not_joint hs (explicit h)).elim
  · exact (Outer.not_joint hs (explicit h)).elim
  · exact (small_excludes (mem_filter.mp hs).1 h).elim

theorem Drawing.old (hp : p ∈ t) (hs : p.val.1 ∈ P.J) :
    p.val.1 ∈ edge P y D (D p.val.1) := by
  rcases F.cases hp with h|h|h|h
  · exact (Outer.not_joint (Pins.small (F.vis.sub h)) hs).elim
  · exact mem_filter.mpr ⟨(mem_filter.mp h).1,rfl⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp h).1,rfl⟩
  · exact (small_excludes (mem_filter.mp hs).1 h).elim

theorem Drawing.lower (hp : p ∈ t) (hl : p.val.1 ∈ edge P y D a) :
    bot p < height p/4 ∧ top p ≤ P.r := by
  have b := F.low p hp (mem_union_left _ hl)
  obtain ⟨_,hg,hu⟩ := band R.fits R.sides hl
  change _ < ((height p:ℚ):ℝ)/4 at hg
  have lt := b.trans_lt hg
  have hh : (bot p:ℝ) + height p ≤ P.r := (add_le_add_left b _).trans hu
  unfold top
  exact ⟨by exact_mod_cast lt,by exact_mod_cast hh⟩

theorem Drawing.upper (hp : p ∈ t) (hl : p.val.1 ∈ edge P y D (!a)) :
    P.X.capacity - top p < height p/4 ∧ P.X.capacity - bot p ≤ P.r := by
  obtain ⟨_,hg,hu⟩ := band R.fits R.sides hl
  have ht := F.high p hp hl
  have lt := ht.trans_lt hg
  have hh : (P.X.capacity:ℝ) - bot p ≤ P.r := by
    unfold top height at ht
    push_cast at ht
    linarith only [ht,hu]
  unfold height
  exact ⟨by exact_mod_cast lt,by exact_mod_cast hh⟩

theorem Drawing.added (hp : p ∈ t) (hu : p.val.1 ∈ U) :
    2*B*height p < bot p ∧ top p ≤ P.r := by
  have hd := F.vis.sub hu
  have hh := (R.pair _ hd).wide R.fits R.sides R.valid (Pins.sub hd)
  have hc : 98*B*height p < P.X.height (R.floor p.val.1) := by
    unfold height
    exact_mod_cast hh
  have hl := F.low p hp (mem_union_right _ hu)
  have hn := (mem_filter.mp (Pins.small hd)).1
  have hh' := R.sides.range p.val.1 hn
  rw [(mem_T (Pins.sub hd)).2.1] at hh'
  have ht := hh'.trans (Rat.cast_le.mpr (Classes.room_bounds R.fits hn).2)
  have he : (bot p:ℝ) + height p ≤ P.r := (add_le_add_left hl _).trans ht
  have hb : 0 < B := zero_lt_one.trans_le R.valid.unit
  exact ⟨by linarith only [hc,F.hold p hp (Pins.small hd),mul_pos hb (Contact.Drawing.positive p)],
    by unfold top; exact_mod_cast he⟩

theorem Drawing.zone_eq (hp : p ∈ t) : zone B P.r w p = true ↔ p.val.1 ∈ P.S := by
  rw [zone_iff]
  constructor
  · rintro ⟨_,hb,ht⟩
    have hh := Contact.Drawing.positive p
    rcases F.cases hp with h|h|h|h
    · exact Pins.small (F.vis.sub h)
    · linarith only [hb,(F.lower hp h).1,hh,le_mul_of_one_le_left hh.le R.valid.unit]
    · unfold top at ht
      linarith only [ht,(F.upper hp h).2,hh,F.geom.room]
    · unfold top at ht
      linarith only [ht,h,hh,F.geom.gap,Contact.Drawing.floor p]
  · intro hs
    have hu := F.tiny hp hs
    exact ⟨(F.vis.color _ hu).1,F.added hp hu⟩

end SAP.Joint
