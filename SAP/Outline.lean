/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RealShape

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section
open scoped Classical

structure Outline (P : Set Point) (k B : ℕ) where
  closed : IsClosed P
  cells : List Cell
  walls : List Cell
  size : cells.length ≤ k
  cost : walls.length ≤ B
  flat : ∀ b ∈ walls, b.flat
  cover : ∀ z, z ∈ P ↔ ∃ b ∈ cells, z ∈ b.box
  edge : ∀ z, z ∈ frontier P ↔ ∃ b ∈ walls, z ∈ b.box

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι)) (f : Axis)

def Clocks := ∀ i ∈ L, ∃ k, i.val.2.2 = X.start k

variable {L} {P Q : Set Point} {i : Place X} {k B : ℕ}

theorem inside_iff :
    i ∈ (disk L tag f P).inside ↔ i ∈ L ∧ picture L tag f i ⊆ interior P :=
  mem_filter.trans (and_congr_left fun _ => List.mem_toFinset)

theorem boundary_iff :
    i ∈ (disk L tag f P).boundary ↔ i ∈ L ∧ ∃ z ∈ picture L tag f i, z ∈ frontier P :=
  mem_filter.trans (and_congr_left fun _ => List.mem_toFinset)

theorem side (hc : Clocks L) (closed : IsClosed P)
    (hi : i ∈ L) (h : i ∉ (disk L tag f P).boundary) :
    i ∈ (disk L tag f P).inside ∨ picture L tag f i ⊆ Pᶜ := by
  have two : picture L tag f i ⊆ interior P ∪ Pᶜ := by
    intro z hz
    by_cases hz' : z ∈ P
    · left
      by_contra hn
      exact h ((boundary_iff tag f).mpr ⟨hi,z,hz,subset_closure hz',hn⟩)
    · exact .inr hz'
  have sep : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr fun _ a b => b (interior_subset a)
  exact (IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl sep two
    (connected tag f hi (hc _ hi))).imp_left (fun k => (inside_iff tag f).mpr ⟨hi,k⟩)

theorem whole (hc : Clocks L) (closed : IsClosed P) :
    i ∈ (disk L tag f P).inside ↔
      (i ∈ L ∧ loc tag f i ∈ P) ∧ i ∉ (disk L tag f P).boundary := by
  constructor
  · intro h
    obtain ⟨hl,ha⟩ := (inside_iff tag f).mp h
    exact ⟨⟨hl,interior_subset (ha (picture_mem tag f hl))⟩,
      disjoint_left.mp (disk L tag f P).disjoint h⟩
  · rintro ⟨⟨hi,hp⟩,hb⟩
    exact (side tag f hc closed hi hb).resolve_right (fun k => k (picture_mem tag f hi) hp)

theorem Outline.walls_hit (D : Outline P k B) {E : Finset ℚ} (he : coords L tag ⊆ E) :
    i ∈ (disk L tag f P).boundary ↔ ∃ w ∈ D.walls.map (f.wall E), hits L tag w i := by
  rw [boundary_iff]
  constructor
  · rintro ⟨hi,z,hz,hb⟩
    obtain ⟨b,hm,hw⟩ := (D.edge z).mp hb
    exact ⟨_,List.mem_map.mpr ⟨b,hm,rfl⟩,(true_hit tag f he hi (D.flat b hm)).mpr ⟨z,hz,hw⟩⟩
  · rintro ⟨w,hw,h⟩
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hw
    obtain ⟨z,hz,hb⟩ := (true_hit tag f he h.choose (D.flat b hm)).mp h
    exact ⟨h.choose,z,hz,(D.edge z).mpr ⟨b,hm,hb⟩⟩

theorem Outline.traced (D : Outline P k B) (hc : Clocks L) :
    Represented L tag (disk L tag f P) k B := by
  let E := coords L tag
  refine ⟨D.cells.map (f.window E),D.walls.map (f.wall E),by simpa using D.size,
    by simpa using D.cost,fun _ => D.walls_hit tag f (Subset.refl _),fun i => ?_⟩
  rw [whole tag f hc D.closed]
  refine and_congr_left fun _ => and_congr_right fun hi => ?_
  obtain ⟨_,_,hx,hy⟩ := seen tag hi
  rw [D.cover]
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,(f.on_window E hx hy b).mpr h⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hb
    exact ⟨c,hm,(f.on_window E hx hy c).mp h⟩

end
end SAP.Contact.Drawing
