/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterBand
public import SAP.PaneRecover

@[expose] public section

/-! Ordinary copies have a vertical identity segment between the two
outer margins. Direct extras protect the full body. In the other trial
their private segment runs up to the middle of the band's free interval. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection
variable {ι : Type} {X : Instance ι}

abbrev Copy (X : Instance ι) := Place X × Bool

def data (X : Instance ι) : Candidates X (Copy X) where
  name i := i.1.val.1
  addr i := bot i.1
  nonneg i := floor i.1
  top i := Drawing.ceiling i.1

def admissible (far : Bool) (p : Place X) :=
  if far then decide (height p ≤ bot p ∧ 4 * top p ≤ ceiling (height p) ∧
    p.val.2.2 = X.start p.val.1)
  else decide (top p < 2*height p)

def pool (L : List (Place X)) (far : Bool) : List (Copy X) :=
  L.map (·,false) ++ (L.filter (admissible far)).map (·,true)

theorem member {L : List (Place X)} {far : Bool} (i : Copy X) :
    i ∈ pool L far ↔ i.1 ∈ L ∧ (i.2 = true → admissible far i.1) := by
  obtain ⟨p,b⟩ := i
  cases b <;> simp [pool]

variable (L : List (Place X)) (p : Place X) (hp : p ∈ L)

def full : Span where
  lo := (bar L p hp).lo
  hi := max (X.capacity-height p/2) (vertical L p hp).hi
  valid := (bar L p hp).valid.trans (le_max_right _ _)

def extended : Span where
  lo := (vertical L p hp).lo
  hi := max (ceiling (height p)/2) (vertical L p hp).hi
  valid := (vertical L p hp).valid.trans (le_max_right _ _)

theorem full_sub {z : ℚ} (h : (vertical L p hp).Has z) : (full L p hp).Has z :=
  ⟨(contains hp h).1,h.2.trans (le_max_right _ _)⟩

theorem extended_sub {z : ℚ} (h : (vertical L p hp).Has z) : (extended L p hp).Has z :=
  ⟨h.1,h.2.trans (le_max_right _ _)⟩

variable [Fintype ι] (tag : ι ↪ Fin (Fintype.card ι))

def post (far extra : Bool) : Window :=
  if extra then
    if far then ⟨singletonSpan (time tag p), extended L p hp⟩
    else ⟨Time.body X p.val.1,vertical L p hp⟩
  else ⟨singletonSpan (time tag p),full L p hp⟩

variable [DecidableEq ι] (far : Bool)

def label (i : Copy X) : Pane :=
  if h : i.1 ∈ L ∧ (Time.body X i.1.val.1).Has (time tag i.1) then
    ⟨⟨Time.body X i.1.val.1,vertical L i.1 h.1⟩,post L i.1 h.1 tag far i.2,
      time tag i.1,center i.1,⟨h.2,middle h.1⟩,by
        unfold post
        split
        · split
          · exact ⟨single.mpr rfl,extended_sub _ _ _ (middle h.1)⟩
          · exact ⟨h.2,middle h.1⟩
        · exact ⟨single.mpr rfl,full_sub _ _ _ (middle h.1)⟩⟩
  else
    ⟨mark tag i.1,mark tag i.1,time tag i.1,center i.1,
      ⟨single.mpr rfl,single.mpr rfl⟩,⟨single.mpr rfl,single.mpr rfl⟩⟩

variable {L p} {i : Copy X}
theorem body_eq (hi : i.1 ∈ L) (ht : ∃ k, i.1.val.2.2 = X.start k) :
    (label L tag far i).rect = ⟨Time.body X i.1.val.1,vertical L i.1 hi⟩ ∧
    (label L tag far i).post = post L i.1 hi tag far i.2 := by
  rw [label,dite_eq_left (And.intro hi (private_slot tag ht))]
  exact ⟨rfl,rfl⟩

end SAP.Outer
