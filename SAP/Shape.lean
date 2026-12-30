/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PrivateAddress

@[expose] public section

/-! Legal bodies are disjoint. Every forbidden pair of placements has
intersecting shapes, including placements of one label in disjoint bands. -/
namespace SAP.Contact.Drawing
open Dissection
variable {ι : Type} [Fintype ι] {X : Instance ι} {L : List (Place X)} {p q : Place X}

def At (hp : p ∈ L) (x y : ℚ) :=
  (Time.body X p.val.1).Has x ∧ (vertical L p hp).Has y

theorem conflict (hp : p ∈ L) (hq : q ∈ L) :
    (∃ x y, At hp x y ∧ At hq x y) ↔
      X.Meet p.val.1 q.val.1 ∧ bot p < top q ∧ bot q < top p := by
  constructor
  · rintro ⟨x,y,h,k⟩
    exact ⟨(Time.meet X _ _).mp ⟨x,h.1,k.1⟩,(overlaps hq hp).mp (h.2.1.trans k.2.2),
      (overlaps hp hq).mp (k.2.1.trans h.2.2)⟩
  · rintro ⟨hm,h,k⟩
    obtain ⟨x,hx,kx⟩ := (Time.meet X _ _).mpr hm
    refine ⟨x,max (vertical L p hp).lo (vertical L q hq).lo,⟨hx,le_max_left _ _,?_⟩,
      ⟨kx,le_max_right _ _,?_⟩⟩
    · exact max_le (vertical L p hp).valid ((overlaps hp hq).mpr k)
    · exact max_le ((overlaps hq hp).mpr h) (vertical L q hq).valid

theorem clear (hp : p ∈ L) (hq : q ∈ L) (ok : (data X).ok p q)
    {x y : ℚ} (h : At hp x y) (k : At hq x y) : False := by
  obtain ⟨hm,hb,ht⟩ := (conflict hp hq).mp ⟨x,y,h,k⟩
  exact (ok.2 hm).elim ht.not_ge hb.not_ge

variable (tag : ι ↪ Fin (Fintype.card ι))

def time (p : Place X) : ℚ := Time.instant X tag p.val.1 p.val.2.2
def OnBar (hp : p ∈ L) (x y : ℚ) := x = time tag p ∧ (bar L p hp).Has y
def Shape (hp : p ∈ L) (x y : ℚ) := At hp x y ∨ OnBar tag hp x y

omit [Fintype ι] in
theorem starts {ids : List ι} {S G : List ℚ} (hp : p ∈ candidates X ids S G) :
    ∃ k, p.val.2.2 = X.start k := by
  obtain ⟨u,hu,eq⟩ := List.mem_filterMap.mp hp
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  split at eq
  next =>
    exact ⟨k,by rw [← Option.some.inj eq]⟩
  next => contradiction

theorem private_slot (h : ∃ k, p.val.2.2 = X.start k) :
    (Time.body X p.val.1).Has (time tag p) := by
  obtain ⟨k,hk⟩ := h
  have ha := (of_decide_eq_true p.property).2.2
  rw [time,hk,Time.slot]
  exact hk ▸ ha

theorem distinct (hp : ∃ k, p.val.2.2 = X.start k) (hq : ∃ k, q.val.2.2 = X.start k)
    (ne : p.val.1 ≠ q.val.1) : time tag p ≠ time tag q := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  rw [time,time,hi,hj]
  exact fun e => ne (Time.unique X tag (Nat.cast_injective e))

theorem crosses (hp : p ∈ L) (hq : q ∈ L) (ht : ∃ k, p.val.2.2 = X.start k)
    (ht' : ∃ k, q.val.2.2 = X.start k) (bad : ¬(data X).ok p q) : ∃ x y, Shape tag hp x y ∧ Shape tag hq x y := by
  by_cases hn : p.val.1 = q.val.1
  · rcases le_total (center q) (center p) with le|le
    · obtain ⟨y,hb,hy⟩ := name hp hq hn le
      have h := private_slot tag ht
      rw [hn] at h
      exact ⟨time tag p,y,.inr ⟨rfl,hb⟩,.inl ⟨h,hy⟩⟩
    · obtain ⟨y,hb,hy⟩ := name hq hp hn.symm le
      have h := private_slot tag ht'
      rw [← hn] at h
      exact ⟨time tag q,y,.inl ⟨h,hy⟩,.inr ⟨rfl,hb⟩⟩
  · have no : ¬(X.Meet p.val.1 q.val.1 → top p ≤ bot q ∨ top q ≤ bot p) :=
      fun h => bad ⟨hn,h⟩
    push Not at no
    obtain ⟨x,y,h,k⟩ := (conflict hp hq).mpr ⟨no.1,no.2.2,no.2.1⟩
    exact ⟨x,y,.inl h,.inl k⟩

end SAP.Contact.Drawing
