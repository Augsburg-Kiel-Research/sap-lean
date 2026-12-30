/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Paid

@[expose] public section

/-! A general payment rule. Protect each endpoint fragment. A nested
interval also pays for the nearest relevant fragment in each direction. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

open Dissection
structure Screen (α : Type) where
  small : Finset α
  time : α → Span
  ctr : α → ℚ
  related : α → α → Prop

namespace Screen
open scoped Classical
variable {α : Type} (B : Screen α)

def big (i j : α) := i ∈ B.small ∧ j ∈ B.small ∧ B.related i j

def busy (i : α) (x : ℚ) : Prop := (B.time i).Has x ∧ ∃ j, B.big i j ∧ (B.time j).Has x

def covers (i j : α) := (B.time i).lo ≤ (B.time j).lo ∧ (B.time j).hi ≤ (B.time i).hi

theorem covers.inside {B : Screen α} {i j : α} {x : ℚ} (h : B.covers i j)
    (hx : (B.time j).Has x) : (B.time i).Has x := ⟨h.1.trans hx.1,hx.2.trans h.2⟩

theorem fragment {i : α} {x : ℚ} (hx : B.busy i x) :
    ∃ r : Span, ∀ y, y ∈ Span.component (B.busy i) x ↔ r.Has y := by
  let ends := insert (B.time i).lo (insert (B.time i).hi
    ((B.small.image fun j => (B.time j).lo) ∪ (B.small.image fun j => (B.time j).hi)))
  apply Span.closed (ends := ends) _ hx
  rintro y ⟨hy,j,hij,hj⟩
  have ha : (B.time j).lo ∈ ends := mem_insert_of_mem <| mem_insert_of_mem <|
    mem_union_left _ <| mem_image_of_mem _ hij.2.1
  have hb : (B.time j).hi ∈ ends := mem_insert_of_mem <| mem_insert_of_mem <|
    mem_union_right _ <| mem_image_of_mem _ hij.2.1
  refine ⟨max (B.time i).lo (B.time j).lo,?_,min (B.time i).hi (B.time j).hi,?_,
    max_le hy.1 hj.1,le_min hy.2 hj.2,?_⟩
  · rcases max_choice (B.time i).lo (B.time j).lo with a|a
    · rw [a]; exact mem_insert_self ..
    · rwa [a]
  · rcases min_choice (B.time i).hi (B.time j).hi with a|a
    · rw [a]; exact mem_insert_of_mem (mem_insert_self ..)
    · rwa [a]
  · intro z hl hr
    exact ⟨⟨(max_le_iff.mp hl).1,(le_min_iff.mp hr).1⟩,j,hij,
      (max_le_iff.mp hl).2,(le_min_iff.mp hr).2⟩

theorem across {i j : α} {x y : ℚ} (h : B.big i j)
    (hi : (B.time i).Has x) (hj : (B.time j).Has x)
    (hi' : (B.time i).Has y) (hj' : (B.time j).Has y) :
    y ∈ Span.component (B.busy i) x :=
  fun _ hz => ⟨Span.convex hi hi' hz,j,h,Span.convex hj hj' hz⟩

abbrev Segment (α : Type) := Sum α (α × Set ℚ)

def z (up : Bool) (i : α) := if up then B.ctr i else -B.ctr i

noncomputable def eligible (up : Bool) (j : α) :=
  B.small.filter fun i => B.big i j ∧ B.covers i j ∧ B.z up i ≤ B.z up j

noncomputable def owner (up : Bool) (j : α) (h : (B.eligible up j).Nonempty) :=
  (exists_max_image _ (B.z up) h).choose

theorem owner_spec {j : α} {up : Bool} (h : (B.eligible up j).Nonempty) :
    (B.big (B.owner up j h) j ∧ B.covers (B.owner up j h) j ∧ B.z up (B.owner up j h) ≤ B.z up j) ∧
      ∀ i ∈ B.eligible up j, B.z up i ≤ B.z up (B.owner up j h) :=
  ⟨(mem_filter.mp (exists_max_image _ (B.z up) h).choose_spec.1).2,
    (exists_max_image _ (B.z up) h).choose_spec.2⟩

def horizontal (i : α) (x : ℚ) : Segment α := .inr (i,Span.component (B.busy i) x)

open Classical in
noncomputable def endpoint (i : α) (x : ℚ) : Finset (Segment α) :=
  if B.busy i x then {B.horizontal i x} else ∅

noncomputable def nested (up : Bool) (j : α) : Finset (Segment α) :=
  if h : (B.eligible up j).Nonempty then {B.horizontal (B.owner up j h) (B.time j).lo} else ∅

noncomputable def pay (i : α) : Finset (Segment α) :=
  insert (.inl i) (B.endpoint i (B.time i).lo ∪ B.endpoint i (B.time i).hi ∪
    (B.nested false i ∪ B.nested true i))

theorem few (i : α) : (B.pay i).card ≤ 5 := by
  have he (x) : (B.endpoint i x).card ≤ 1 := by unfold endpoint; split <;> simp
  have hn (a) : (B.nested a i).card ≤ 1 := by unfold nested; split <;> simp
  unfold pay
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_union_le _ _).trans <| Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (he _) (he _)))
    ((card_union_le _ _).trans (Nat.add_le_add (hn _) (hn _)))

end Screen
end SAP.Joint
