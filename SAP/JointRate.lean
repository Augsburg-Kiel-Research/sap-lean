/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointExtraCount
public import SAP.JointUnique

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

open Contact.Drawing (At vertical_ends)

def rate (C d B : ℚ) : ℕ := 66 + ⌈C/d⌉₊ + ⌈extent B⌉₊

variable {x : ℚ} {m : Span} {J : Finset (Item P.X)}
    {s : Finset (Place P.X)}

include F
theorem Drawing.rate_bound (hd : 0 < P.d)
    (safe : (screen P D B t).avoids J x m)
    (hs : s ⊆ t) (pay : ∀ i ∈ s, (screen P D B t).pay i ⊆ J)
    (touch : ∀ i, ∀ hi : i ∈ s, ∃ z, m.Has z ∧ At (F.member _ (hs hi)) x z) :
    s.card ≤ rate P.X.capacity P.d B := by
  let c := s.filter (fun i => m.Has (center i))
  have hit (i) (hi : i ∈ c) : (screen P D B t).Hit J x m i := by
    obtain ⟨hl,hz⟩ := mem_filter.mp hi
    obtain ⟨_,_,h⟩ := touch i hl
    exact ⟨hs hl,pay i hl,h.1,hz⟩
  let b := c.filter (fun i => P.d ≤ height i)
  let e := c.filter (fun i => i.val.1 ∈ P.S)
  let f (z : Bool) := c.filter (fun i => i.val.1 ∈ edge P y D z)
  have he := F.count_extra (s := e) safe (fun i hi => hit i (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2)
  have hb := F.count_large (s := b) hd (fun i hi => hit i (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2)
  have hf (z) := F.count_old (s := f z) (c := z) safe (fun i hi => hit i (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2)
  have sub : c ⊆ (b ∪ e) ∪ (f a ∪ f (!a)) := by
    intro i hi
    rcases F.cases (hs (mem_filter.mp hi).1) with h|h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,Pins.small (F.vis.sub h)⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have ht := vertical_ends (fun i hi j hj => F.legal i (hs hi) j (hs hj))
    (fun i hi => F.member i (hs hi)) touch
  have hh : c.card + (s.filter fun p => ¬m.Has (center p)).card = s.card :=
    card_filter_add_card_filter_not ..
  have ha (z) : (f z).card ≤ 32 := by exact_mod_cast hf z
  have ha' := ha a
  have hu' := ha (!a)
  have he' : e.card ≤ ⌈extent B⌉₊ := by exact_mod_cast he.trans (Nat.le_ceil _)
  have hb' : b.card ≤ ⌈P.X.capacity/P.d⌉₊ := by exact_mod_cast hb.trans (Nat.le_ceil _)
  unfold rate
  omega

end SAP.Joint
