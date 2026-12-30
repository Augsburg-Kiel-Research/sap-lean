/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Shape

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    {L : List (Place X)} {s : Finset (Place X)} {v : Span}

theorem point (h : Legal (data X).ok s) (sub : ∀ p ∈ s, p ∈ L) (x y : ℚ)
    (touch : ∀ p, ∀ hp : p ∈ s, At (sub p hp) x y) : s.card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra ne
  exact clear _ _ (h p hp q hq ne) (touch _ hp) (touch _ hq)

theorem endpoints (h : Legal (data X).ok s) (sub : ∀ p ∈ s, p ∈ L) (x y u w : ℚ)
    (touch : ∀ p, ∀ hp : p ∈ s, At (sub p hp) x y ∨ At (sub p hp) u w) : s.card ≤ 2 := by
  classical
  let f (p : Place X) := ∃ hp : p ∈ L, At hp x y
  let a := s.filter f
  let b := s.filter fun i => ¬f i
  have ha : a ⊆ s := filter_subset _ _
  have hb : b ⊆ s := filter_subset _ _
  have left : a.card ≤ 1 := by
    refine point (fun i hi j hj => h i (ha hi) j (ha hj)) (fun p hp => sub p (ha hp)) x y ?_
    intro p hp
    obtain ⟨_,h'⟩ := (mem_filter.mp hp).2
    exact h'
  have right : b.card ≤ 1 := by
    refine point (fun i hi j hj => h i (hb hi) j (hb hj)) (fun p hp => sub p (hb hp)) u w ?_
    intro p hp
    exact (touch p (hb hp)).resolve_left (fun ht => (mem_filter.mp hp).2 ⟨_,ht⟩)
  have he : a.card + b.card = s.card := card_filter_add_card_filter_not ..
  omega

variable {tag : ι ↪ Fin (Fintype.card ι)} {x y : ℚ}

/-- A horizontal side missing the surviving bars hits at most two bodies. -/
theorem horizontal (h : Legal (data X).ok s) (sub : ∀ p ∈ s, p ∈ L)
    (clock : ∀ p ∈ s, ∃ k, p.val.2.2 = X.start k)
    (touch : ∀ p, ∀ hp : p ∈ s, ∃ t, v.Has t ∧ Shape tag (sub p hp) t y)
    (safe : ∀ p, ∀ hp : p ∈ s, ∀ t, v.Has t → ¬OnBar tag (sub p hp) t y) :
    s.card ≤ 2 := by
  apply endpoints h sub v.lo y v.hi y
  intro p hp
  obtain ⟨t,ht,shape⟩ := touch p hp
  have body := shape.resolve_right (safe p hp t ht)
  by_cases hl : (Time.body X p.val.1).Has v.lo
  · exact .inl ⟨hl,body.2⟩
  by_cases hr : (Time.body X p.val.1).Has v.hi
  · exact .inr ⟨hr,body.2⟩
  obtain ⟨l,r⟩ := Span.endpoint_or_contains ht body.1 hl hr
  have pt := private_slot tag (clock p hp)
  exact (safe p hp _ ⟨l.le.trans pt.1,pt.2.trans r.le⟩
    ⟨rfl,contains _ body.2⟩).elim

/-- All vertical intersections away from the endpoints cross the center. -/
theorem vertical_ends (h : Legal (data X).ok s) (sub : ∀ p ∈ s, p ∈ L)
    (touch : ∀ p, ∀ hp : p ∈ s, ∃ t, v.Has t ∧ At (sub p hp) x t) :
    (s.filter fun p => ¬v.Has (center p)).card ≤ 2 := by
  let e := s.filter fun p => ¬v.Has (center p)
  have he : e ⊆ s := filter_subset _ _
  apply endpoints (fun i hi j hj => h i (he hi) j (he hj))
    (fun p hp => sub p (he hp)) x v.lo x v.hi
  intro p hp
  obtain ⟨t,ht,body⟩ := touch p (he hp)
  by_cases hl : (vertical L p (sub p (he hp))).Has v.lo
  · exact .inl ⟨body.1,hl⟩
  by_cases hr : (vertical L p (sub p (he hp))).Has v.hi
  · exact .inr ⟨body.1,hr⟩
  obtain ⟨l,r⟩ := Span.endpoint_or_contains ht body.2 hl hr
  have m := middle (sub p (he hp))
  exact ((mem_filter.mp hp).2 ⟨l.le.trans m.1,m.2.trans r.le⟩).elim

end SAP.Contact.Drawing
