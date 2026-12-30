/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterIdent

@[expose] public section

/-! Only white tasks sufficiently far above the lower boundary can be
extras. All copies of an extra use the same end of its private segment,
even when the supporting task has been deleted. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

open Contact Contact.Drawing Dissection
variable {X : Instance ι} {p q : Place X} {L : List (Place X)} (B r : ℚ)
    (w : ι → Bool) (d : Bool)

def zone (p : Place X) : Bool :=
  w p.val.1 && decide (2*B*height p < bot p ∧ top p ≤ r)

theorem zone_iff : zone B r w p = true ↔ w p.val.1 ∧ 2*B*height p < bot p ∧ top p ≤ r := by
  simp [zone]

def beam (hp : p ∈ L) : Span :=
  if zone B r w p then
    if d then
      ⟨(vertical L p hp).lo,max r (vertical L p hp).hi,(vertical L p hp).valid.trans (le_max_right _ _)⟩
    else
      ⟨min (2*B*height p) (vertical L p hp).lo,(vertical L p hp).hi,
        (min_le_right _ _).trans (vertical L p hp).valid⟩
  else if w p.val.1 then Outer.full L p hp else bar L p hp

theorem beam_sub (hp : p ∈ L) {z : ℚ} (hz : (vertical L p hp).Has z) :
    (beam B r w d hp).Has z := by
  unfold beam
  split
  · split
    · exact ⟨hz.1,hz.2.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans hz.1,hz.2⟩
  · split
    · exact Outer.full_sub _ _ _ hz
    · exact contains _ hz

variable [Fintype ι] [DecidableEq ι] (tag : ι ↪ Fin (Fintype.card ι))

def label (L : List (Place X)) (p : Place X) : Pane :=
  if h : p ∈ L ∧ (Time.body X p.val.1).Has (time tag p) then
    ⟨⟨Time.body X p.val.1,vertical L p h.1⟩,
      ⟨singletonSpan (time tag p),beam B r w d h.1⟩,
      time tag p,center p,⟨h.2,middle h.1⟩,
      ⟨single.mpr rfl,beam_sub _ _ _ _ _ (middle h.1)⟩⟩
  else
    ⟨mark tag p,mark tag p,time tag p,center p,
      ⟨single.mpr rfl,single.mpr rfl⟩,⟨single.mpr rfl,single.mpr rfl⟩⟩

theorem body_eq (hp : p ∈ L) (ht : ∃ k, p.val.2.2 = X.start k) :
    (label B r w d tag L p).rect = ⟨Time.body X p.val.1,vertical L p hp⟩ ∧
    (label B r w d tag L p).post = ⟨singletonSpan (time tag p),beam B r w d hp⟩ := by
  rw [label,dite_eq_left (And.intro hp (private_slot tag ht))]
  exact ⟨rfl,rfl⟩

end SAP.Joint
