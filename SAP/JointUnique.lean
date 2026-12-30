/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointFree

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

open Contact.Drawing (Window)
abbrev Item (X : Instance ι) := Screen.Segment (Place X)

noncomputable def win {X : Instance ι} (E : Place X → Contact.Drawing.Pane) : Item X → Window
  | .inl p => (E p).post
  | .inr (p,T) => ⟨Outer.hull T,Contact.Drawing.singletonSpan (center p)⟩

omit [DecidableEq ι] in
theorem on_fragment {E : Place P.X → Contact.Drawing.Pane} {T : Set ℚ} {x z : ℚ}
    (h : Sum.inr (p,T) ∈ (screen P D B t).collection t) :
    (win E (.inr (p,T))).on x z ↔ x ∈ T ∧ center p = z := by
  have he := (screen P D B t).paid_closed h
  simp only [win,Window.on,Outer.hull,dite_eq_left he,Contact.Drawing.single]
  exact and_congr_left fun _ => (he.choose_spec x).symm

include F

theorem Drawing.unique (e : Item P.X) (he : e ∈ (screen P D B t).collection t)
    (f : Item P.X) (hf : f ∈ (screen P D B t).collection t) (x z : ℚ)
    (u : (win (label B P.r w d tag L) e).on x z)
    (v : (win (label B P.r w d tag L) f).on x z) : e = f := by
  let S := screen P D B t
  let E := label B P.r w d tag L
  have hor {T : Set ℚ} {p : Place P.X} (h : Sum.inr (p,T) ∈ S.collection t)
      (u : (win E (.inr (p,T))).on x z) :
      x ∈ T ∧ S.busy p x ∧ center p = z := by
    obtain ⟨hx,hz⟩ := (on_fragment h).mp u
    exact ⟨hx,S.paid_busy h hx,hz⟩
  have bar {p : Place P.X} (h : Sum.inl p ∈ S.collection t)
      (u : (win E (.inl p)).on x z) :
      x = time tag p ∧ (beam B P.r w d (F.member _ (S.paid_bar h))).Has z := by
    have hl := F.member _ (S.paid_bar h)
    change ((label B P.r w d tag L p).post).on x z at u
    rw [(body_eq B P.r w d tag hl (F.clock _ hl)).2] at u
    exact ⟨(Contact.Drawing.single.mp u.1).symm,u.2⟩
  rcases e with p|⟨p,T⟩ <;> rcases f with q|⟨q,V⟩
  · have eq := (bar he u).1.symm.trans (bar hf v).1
    have hp := S.paid_bar he
    have hq := S.paid_bar hf
    by_cases ne : p = q
    · rw [ne]
    exact (Contact.Drawing.distinct tag (F.clock _ (F.member _ hp))
      (F.clock _ (F.member _ hq)) (F.legal _ hp _ hq ne).1 eq).elim
  · obtain ⟨_,h,rfl⟩ := hor hf v
    obtain ⟨rfl,hb⟩ := bar he u
    exact (F.beam_free tag (S.paid_bar he) h hb).elim
  · obtain ⟨_,h,rfl⟩ := hor he u
    obtain ⟨rfl,hb⟩ := bar hf v
    exact (F.beam_free tag (S.paid_bar hf) h hb).elim
  · obtain ⟨hx,h,h'⟩ := hor he u
    obtain ⟨hy,k,k'⟩ := hor hf v
    have eq := F.unique_center h k (h'.trans k'.symm)
    subst q
    obtain ⟨_,_,rfl⟩ := S.paid_fragment he
    obtain ⟨_,_,rfl⟩ := S.paid_fragment hf
    rw [Span.same hx hy]

end SAP.Joint
