/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeUnknownScore

@[expose] public section

/-!
# Joining local packings across time cuts

A segment can contain tasks extending past either end. Adjacent
segments agree on exactly the labels crossing their common cut and
the rational positions of those labels. Profit is owned by the
segment in which the lifetime starts.
-/
namespace SAP.Quantitative
open Finset
variable {ι : Type} [LinearOrder ι] (X : Instance ι)

structure Tile (ι : Type) where
  l : ℚ
  r : ℚ
  a : Answer ι

namespace Tile

def front (a : Answer ι) (u : ℚ) :=
  (a.tasks.filter (fun i => X.start i < u ∧ u < X.stop i)).image (fun i => (i,a.addr i))

def tail (s : Finset ι) (l : ℚ) := s.filter (fun i => l ≤ X.start i)

def pay (t : Tile ι) := X.value (tail X t.a.tasks t.l)

structure Sound (t : Tile ι) : Prop where
  lt : t.l < t.r
  valid : X.Valid t.a
  meet : ∀ i ∈ t.a.tasks, X.start i < t.r ∧ t.l < X.stop i

def Follows (t u : Tile ι) :=
  t.r = u.l ∧ front X t.a t.r = front X u.a u.l

instance (t u : Tile ι) : Decidable (Follows X t u) := by unfold Follows; infer_instance

def glue (t u : Tile ι) : Tile ι := ⟨t.l,u.r,Rows.join t.a u.a⟩

variable {X} {t u : Tile ι} {i : ι}

theorem mem_front {a : Answer ι} {l y : ℚ} : (i,y) ∈ front X a l ↔
    i ∈ a.tasks ∧ X.start i < l ∧ l < X.stop i ∧ a.addr i = y := by
  simp [front,and_assoc]

theorem Follows.right (h : Follows X t u) (ht : Sound X t)
    (hi : i ∈ t.a.tasks) (hm : t.r < X.stop i) : i ∈ u.a.tasks ∧ u.a.addr i = t.a.addr i := by
  have hh : (i,t.a.addr i) ∈ front X t.a t.r :=
    mem_front.mpr ⟨hi,(ht.meet _ hi).1,hm,rfl⟩
  rw [h.2] at hh
  exact ⟨(mem_front.mp hh).1,(mem_front.mp hh).2.2.2⟩

theorem Follows.left (h : Follows X t u) (hu : Sound X u)
    (hi : i ∈ u.a.tasks) (hm : X.start i < u.l) : i ∈ t.a.tasks ∧ t.a.addr i = u.a.addr i := by
  have hh : (i,u.a.addr i) ∈ front X u.a u.l :=
    mem_front.mpr ⟨hi,hm,(hu.meet _ hi).2,rfl⟩
  rw [← h.2] at hh
  exact ⟨(mem_front.mp hh).1,(mem_front.mp hh).2.2.2⟩

theorem Follows.first (h : Follows X t u) (ht : Sound X t) (hu : Sound X u) :
    front X (glue t u).a t.l = front X t.a t.l := by
  ext ⟨i,y⟩
  rw [mem_front,mem_front]
  change i ∈ t.a.tasks ∪ u.a.tasks ∧ _ ∧ _ ∧ (if i ∈ t.a.tasks then _ else _) = _ ↔ _
  constructor
  · rintro ⟨hi,h₁,h₂,he⟩
    have hh := (mem_union.mp hi).elim id (fun hi =>
      (h.left hu hi (h₁.trans (ht.lt.trans_eq h.1))).1)
    rw [ite_eq_left hh] at he
    exact ⟨hh,h₁,h₂,he⟩
  · rintro ⟨hi,h₁,h₂,he⟩
    exact ⟨mem_union_left _ hi,h₁,h₂,(ite_eq_left hi).trans he⟩

theorem Follows.addr (h : Follows X t u) (ht : Sound X t) (hu : Sound X u)
    (hi : i ∈ u.a.tasks) : (glue t u).a.addr i = u.a.addr i := by
  by_cases hh : i ∈ t.a.tasks
  · exact (ite_eq_left hh).trans (h.left hu hi ((ht.meet _ hh).1.trans_eq h.1)).2
  · exact ite_eq_right hh

theorem Follows.sound (h : Follows X t u) (ht : Sound X t) (hu : Sound X u) :
    Sound X (glue t u) := by
  have left (i : ι) (hi : i ∈ t.a.tasks) : (glue t u).a.addr i = t.a.addr i := ite_eq_left hi
  have both (i : ι) (hi : i ∈ (glue t u).a.tasks) (j : ι) (hj : j ∈ (glue t u).a.tasks)
      (hm : X.Meet i j) :
      (i ∈ t.a.tasks ∧ j ∈ t.a.tasks) ∨ (i ∈ u.a.tasks ∧ j ∈ u.a.tasks) := by
    rcases mem_union.mp hi with h₁ | h₁ <;> rcases mem_union.mp hj with h₂ | h₂
    · exact Or.inl ⟨h₁,h₂⟩
    · rcases lt_or_ge (X.start j) u.l with he|he
      · exact Or.inl ⟨h₁,(h.left hu h₂ he).1⟩
      · exact Or.inr ⟨(h.right ht h₁ (h.1.trans_lt (he.trans_lt hm.2))).1,h₂⟩
    · rcases lt_or_ge (X.start i) u.l with he|he
      · exact Or.inl ⟨(h.left hu h₁ he).1,h₂⟩
      · exact Or.inr ⟨h₁,(h.right ht h₂ (h.1.trans_lt (he.trans_lt hm.1))).1⟩
    · exact Or.inr ⟨h₁,h₂⟩
  have hl := ht.lt.trans_eq h.1
  have hr := h.1.trans_lt hu.lt
  refine ⟨hl.trans hu.lt,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hh|hh
    · rw [left i hh]; exact ht.valid.bottom i hh
    · rw [h.addr ht hu hh]; exact hu.valid.bottom i hh
  · intro i hi
    rcases mem_union.mp hi with hh|hh
    · rw [left i hh]; exact ht.valid.top i hh
    · rw [h.addr ht hu hh]; exact hu.valid.top i hh
  · intro i hi j hj ne hm
    rcases both i hi j hj hm with ⟨a,b⟩ | ⟨a,b⟩
    · rw [left i a,left j b]; exact ht.valid.sep _ a _ b ne hm
    · rw [h.addr ht hu a,h.addr ht hu b]; exact hu.valid.sep _ a _ b ne hm
  · intro i hi
    rcases mem_union.mp hi with hh | hh
    · exact ⟨(ht.meet _ hh).1.trans hr,(ht.meet _ hh).2⟩
    · exact ⟨(hu.meet _ hh).1,hl.trans (hu.meet _ hh).2⟩

theorem Follows.pay (h : Follows X t u) (ht : Sound X t) (hu : Sound X u) :
    Tile.pay X (glue t u) = Tile.pay X t + Tile.pay X u := by
  have hd : Disjoint (tail X t.a.tasks t.l) (tail X u.a.tasks u.l) :=
    disjoint_left.mpr fun _ hi hj =>
      ((ht.meet _ (mem_filter.mp hi).1).1.trans_eq h.1).not_ge (mem_filter.mp hj).2
  have he : tail X (glue t u).a.tasks t.l = tail X t.a.tasks t.l ∪ tail X u.a.tasks u.l := by
    ext i
    simp only [tail,glue,Rows.join,mem_filter,mem_union]
    constructor
    · rintro ⟨h₁|h₁,h₂⟩
      · exact Or.inl ⟨h₁,h₂⟩
      rcases lt_or_ge (X.start i) u.l with ha | ha
      · exact Or.inl ⟨(h.left hu h₁ ha).1,h₂⟩
      · exact Or.inr ⟨h₁,ha⟩
    · rintro (⟨hh,he⟩|⟨hh,he⟩)
      · exact ⟨Or.inl hh,he⟩
      · exact ⟨Or.inr hh,(ht.lt.trans_eq h.1).le.trans he⟩
  change X.value (tail X (glue t u).a.tasks t.l) = _
  rw [he]
  exact sum_union hd

end Tile
end SAP.Quantitative
