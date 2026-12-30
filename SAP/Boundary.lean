/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Candidates

@[expose] public section

/-! A disk is represented by its inside and boundary incidence sets.
A shape outside the disk which misses its boundary cannot conflict with
a shape strictly inside. This is the only connectedness fact used by
the boundary lists. -/
namespace SAP.Dissection
open Finset
variable {α : Type} [DecidableEq α]

structure Disk (α : Type) where
  inside : Region α
  boundary : Finset α
  disjoint : Disjoint inside boundary
  deriving DecidableEq

variable (ok : α → α → Prop) [DecidableRel ok]

def index (p : Disk α) (L : Finset α) :=
  p.inside.filter fun i => ∀ j ∈ L, ok j i

def child (p : Disk α) (L G : Finset α) := index ok p ((L ∪ G) ∩ p.boundary)

def cut (L G : Finset α) (ps : Finset (Disk α)) : Rule α :=
  ⟨G,ps.image fun p => child ok p L G⟩

def Separates (p : Disk α) (allowed : Finset α) : Prop :=
  ∀ i ∈ p.inside, ∀ j ∈ allowed, j ∉ p.inside → j ∉ p.boundary → ok j i

structure Split (p : Disk α) (L G : Finset α) (ps : Finset (Disk α)) : Prop where
  boundary : L ⊆ p.boundary
  guess : G ⊆ index ok p L
  valid : Legal ok G
  inside : ∀ b ∈ ps, b.inside ⊆ p.inside
  cut : ∀ b ∈ ps, Disjoint b.inside G
  separates : ∀ b ∈ ps, Separates ok b (L ∪ G)
  apart : ∀ b ∈ ps, ∀ c ∈ ps, b ≠ c → Cross ok b.inside c.inside

variable {ok} {p b c : Disk α} {L G : Finset α} {ps : Finset (Disk α)}

theorem Split.outside (h : Split ok p L G ps) (hb : b ∈ ps)
    {j : α} (hj : j ∈ L ∪ G) : j ∉ b.inside := by
  intro hi
  rcases mem_union.mp hj with hL | hG
  · exact disjoint_left.mp p.disjoint (h.inside b hb hi) (h.boundary hL)
  · exact disjoint_left.mp (h.cut b hb) hi hG

theorem Split.permitted (h : Split ok p L G ps) (hb : b ∈ ps)
    {i : α} (hi : i ∈ child ok b L G) {j : α} (hj : j ∈ L ∪ G) : ok j i := by
  obtain ⟨hin,hclear⟩ := mem_filter.mp hi
  by_cases touch : j ∈ b.boundary
  · exact hclear j (mem_inter.mpr ⟨hj,touch⟩)
  · exact h.separates b hb i hin j hj (h.outside hb hj) touch

theorem Split.sound (h : Split ok p L G ps) :
    Sound ok (index ok p L) (Dissection.cut ok L G ps) := by
  refine ⟨h.guess,h.valid,?_,?_,?_⟩
  · intro B hB i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    exact mem_filter.mpr ⟨h.inside b hb (mem_filter.mp hi).1,
      fun j hj => h.permitted hb hi (mem_union_left _ hj)⟩
  · intro B hB i hi j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    have hu := mem_union_right L hi
    exact ⟨fun e => h.outside hb hu (e.symm ▸ (mem_filter.mp hj).1),
      h.permitted hb hj hu⟩
  · intro B hB C hC ne i hi j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hC
    exact h.apart b hb c hc (fun e => ne (by rw [e])) i (mem_filter.mp hi).1 j
      (mem_filter.mp hj).1

/-- All surviving choices strictly inside a child pass its new list. -/
theorem child_mem {s : Finset α} (hs : s ⊆ index ok p L)
    (legal : Legal ok s) (hg : G ⊆ s) (hcut : Disjoint b.inside G)
    {i : α} (hi : i ∈ s) (hb : i ∈ b.inside) : i ∈ child ok b L G := by
  refine mem_filter.mpr ⟨hb,?_⟩
  intro j hj
  rcases mem_union.mp (mem_inter.mp hj).1 with h | h
  · exact (mem_filter.mp (hs hi)).2 j h
  · exact legal j (hg h) i hi (by rintro rfl; exact disjoint_left.mp hcut hb h)

theorem Split.derive (h : Split ok p L G ps) {s : Finset α}
    (hs : s ⊆ index ok p L) (legal : Legal ok s) (hg : G ⊆ s)
    (cover : ∀ i ∈ s, i ∉ G → ∃ b ∈ ps, i ∈ b.inside)
    {rules : Region α → List (Rule α)}
    (hr : Dissection.cut ok L G ps ∈ rules (index ok p L))
    (ih : ∀ b ∈ ps, Derives rules (child ok b L G) (s ∩ child ok b L G)) :
    Derives rules (index ok p L) s := by
  let f (B : Region α) := s ∩ B
  have he : join (Dissection.cut ok L G ps) f = s := by
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with h' | h'
      · exact hg h'
      obtain ⟨B,_,hB⟩ := mem_biUnion.mp h'
      exact (mem_inter.mp hB).1
    intro hi
    by_cases hG : i ∈ G
    · exact mem_union_left _ hG
    obtain ⟨b,hb,h'⟩ := cover i hi hG
    have hc := child_mem hs legal hg (h.cut b hb) hi h'
    exact mem_union_right _ (mem_biUnion.mpr ⟨child ok b L G,
      mem_image.mpr ⟨b,hb,rfl⟩,mem_inter.mpr ⟨hi,hc⟩⟩)
  rw [← he]
  apply Derives.branch hr f
  intro B hB
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
  exact ih b hb

end SAP.Dissection
