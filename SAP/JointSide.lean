/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointRate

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

open Contact.Drawing (At Pane Wall endpoints single private_slot)
variable {J : Finset (Item P.X)} {tag : ι ↪ Fin (Fintype.card ι)}

include F

theorem Drawing.side (hd : 0 < P.d) (hJ : J ⊆ (screen P D B t).collection t)
    (wall : Wall) (safe : Pane.wallSafe (win (label B P.r w d tag L)) J wall)
    (s : Finset (Place P.X)) (hs : s ⊆ Payments.keep t (screen P D B t).pay J)
    (ht : ∀ i ∈ s, Pane.hits L (label B P.r w d tag L) wall i) :
    s.card ≤ rate P.X.capacity P.d B := by
  have sub : s ⊆ t := hs.trans (filter_subset _ _)
  have pay (i) (hi : i ∈ s) := (mem_filter.mp (hs hi)).2
  have paid (i) (hi : i ∈ s) : Sum.inl i ∈ J := pay i hi ((screen P D B t).self i)
  have hit (i) (hi : i ∈ s) : ∃ x z, wall.on x z ∧ At (F.member _ (sub hi)) x z := by
    obtain ⟨_,x,z,hw,ha⟩ := ht i hi
    have he := ha.resolve_right (safe _ (paid i hi) x z hw)
    have hl := F.member _ (sub hi)
    rw [(body_eq B P.r w d tag hl (F.clock _ hl)).1] at he
    exact ⟨x,z,hw,he⟩
  cases wall with
  | vertical x m =>
    have h : (screen P D B t).avoids J x m := by
      intro i T he hx hy
      exact safe _ he x (center i) ⟨hy,rfl⟩ ((on_fragment (hJ he)).mpr ⟨hx,rfl⟩)
    apply F.rate_bound hd h sub pay
    intro i hi
    obtain ⟨_,z,⟨hv,rfl⟩,ha⟩ := hit i hi
    exact ⟨z,hv,ha⟩
  | horizontal z m =>
    apply le_trans _ (show 2 ≤ rate P.X.capacity P.d B by unfold rate; omega)
    apply endpoints (fun i hi j hj => F.legal _ (sub hi) _ (sub hj))
      (fun i hi => F.member _ (sub hi)) m.lo z m.hi z
    intro i hi
    obtain ⟨x,_,⟨hv,rfl⟩,ha⟩ := hit i hi
    by_cases hl : (Time.body P.X i.val.1).Has m.lo
    · exact .inl ⟨hl,ha.2⟩
    by_cases hr : (Time.body P.X i.val.1).Has m.hi
    · exact .inr ⟨hr,ha.2⟩
    obtain ⟨l,r⟩ := Span.endpoint_or_contains hv ha.1 hl hr
    have hi' := F.member _ (sub hi)
    have pt := private_slot tag (F.clock _ hi')
    apply False.elim
    apply safe _ (paid _ hi) (time tag i) z ⟨⟨l.le.trans pt.1,pt.2.trans r.le⟩,rfl⟩
    change (label B P.r w d tag L i).post.on _ _
    rw [(body_eq B P.r w d tag hi' (F.clock _ hi')).2]
    exact ⟨single.mpr rfl,beam_sub _ _ _ _ _ ha.2⟩

theorem Drawing.walls (hd : 0 < P.d) (hJ : J ⊆ (screen P D B t).collection t)
    (ws : List Wall) (hw : ∀ v ∈ ws, Pane.wallSafe (win (label B P.r w d tag L)) J v)
    (s : Finset (Place P.X)) (hs : s ⊆ Payments.keep t (screen P D B t).pay J)
    (touch : ∀ p ∈ s, ∃ v ∈ ws, Pane.hits L (label B P.r w d tag L) v p) :
    s.card ≤ ws.length * rate P.X.capacity P.d B := by
  induction ws generalizing s with
  | nil =>
    have : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using touch p hp
    simp [this]
  | cons v ws ih =>
    let f := Pane.hits L (label B P.r w d tag L) v
    have H := F.side hd hJ v (hw v List.mem_cons_self) (s.filter f) ((filter_subset _ _).trans hs)
      (fun p hp => (mem_filter.mp hp).2)
    have T : (s.filter fun p => ¬f p).card ≤ ws.length * rate P.X.capacity P.d B := by
      apply ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) _ ((filter_subset _ _).trans hs)
      intro p hp
      obtain ⟨v,hv,ht⟩ := touch p (mem_filter.mp hp).1
      refine ⟨v,(List.mem_cons.mp hv).resolve_left ?_,ht⟩
      rintro rfl
      exact (mem_filter.mp hp).2 ht
    rw [List.length_cons,Nat.succ_mul,←card_filter_add_card_filter_not f,add_comm]
    exact Nat.add_le_add T H

end SAP.Joint
