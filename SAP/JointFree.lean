/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointDistance
public import SAP.JointSupport
public import SAP.JointWhite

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

theorem Drawing.beam_free (hp : p ∈ t) (h : (screen P D B t).busy q (time tag p)) :
    ¬(beam B P.r w d (F.member _ hp)).Has (center q) := by
  obtain ⟨aq,v,⟨hq,hv,rel⟩,av⟩ := h
  by_cases hs : p.val.1 ∈ P.S
  · rcases rel with ⟨hj,hk,_,big⟩|⟨hj,hk,big⟩
    · exact F.extra_old tag hp hq hs hj hk big aq av
    · intro hb
      obtain ⟨hh,hc⟩ := F.extra_extra tag hp hq hv hs hj hk aq av hb
      exact big.elim hh.not_gt hc.not_gt
  · rcases rel with ⟨hj,hk,_,big⟩|⟨hj,_,_⟩
    · exact F.old_old tag hp hq hs hj hk big aq av
    · exact F.old_extra tag hp hq hs hj aq

theorem Drawing.unique_center {x : ℚ} (hp : (screen P D B t).busy p x)
    (hq : (screen P D B t).busy q x) (he : center p = center q) : p = q := by
  by_contra ne
  have h := (Classical.choose_spec hp.2).1.1
  have k := (Classical.choose_spec hq.2).1.1
  exact Contact.Drawing.clear (F.member _ h) (F.member _ k) (F.legal _ h _ k ne)
    (x := x) (y := center p) ⟨hp.1,middle _⟩ ⟨hq.1,he.symm ▸ middle _⟩

end SAP.Joint
