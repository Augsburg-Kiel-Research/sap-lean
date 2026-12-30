/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PaneReal

@[expose] public section

namespace SAP.Contact.Drawing.Pane
open Dissection Finset
noncomputable section
open scoped Classical

variable {α : Type} [DecidableEq α] (L : List α) (F : α → Pane) (f : Axis)

variable {L} {P Q : Set Point} {i : α} {k B : ℕ}

theorem inside_iff :
    i ∈ (disk L F f P).inside ↔ i ∈ L ∧ picture F f i ⊆ interior P :=
  mem_filter.trans (and_congr_left fun _ => List.mem_toFinset)

theorem boundary_iff :
    i ∈ (disk L F f P).boundary ↔ i ∈ L ∧ ∃ z ∈ picture F f i, z ∈ frontier P :=
  mem_filter.trans (and_congr_left fun _ => List.mem_toFinset)

theorem side (closed : IsClosed P)
    (hi : i ∈ L) (h : i ∉ (disk L F f P).boundary) :
    i ∈ (disk L F f P).inside ∨ picture F f i ⊆ Pᶜ := by
  have two : picture F f i ⊆ interior P ∪ Pᶜ := by
    intro z hz
    by_cases hz' : z ∈ P
    · left
      by_contra hn
      exact h ((boundary_iff F f).mpr ⟨hi,z,hz,subset_closure hz',hn⟩)
    · exact .inr hz'
  have sep : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr fun _ a b => b (interior_subset a)
  exact (IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl sep two
    (connected F f i)).imp_left (fun k => (inside_iff F f).mpr ⟨hi,k⟩)

theorem whole (closed : IsClosed P) :
    i ∈ (disk L F f P).inside ↔
      (i ∈ L ∧ loc F f i ∈ P) ∧ i ∉ (disk L F f P).boundary := by
  constructor
  · intro h
    obtain ⟨hl,ha⟩ := (inside_iff F f).mp h
    exact ⟨⟨hl,interior_subset (ha (picture_mem F f i))⟩,
      disjoint_left.mp (disk L F f P).disjoint h⟩
  · rintro ⟨⟨hi,hp⟩,hb⟩
    exact (side F f closed hi hb).resolve_right (fun k => k (picture_mem F f i) hp)

theorem walls_hit (D : Outline P k B) {E : Finset ℚ} (he : coords L F ⊆ E) :
    i ∈ (disk L F f P).boundary ↔ ∃ w ∈ D.walls.map (f.wall E), hits L F w i := by
  rw [boundary_iff]
  constructor
  · rintro ⟨hi,z,hz,hb⟩
    obtain ⟨b,hm,hw⟩ := (D.edge z).mp hb
    exact ⟨_,List.mem_map.mpr ⟨b,hm,rfl⟩,(true_hit F f he hi (D.flat b hm)).mpr ⟨z,hz,hw⟩⟩
  · rintro ⟨w,hw,h⟩
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hw
    obtain ⟨z,hz,hb⟩ := (true_hit F f he h.1 (D.flat b hm)).mp h
    exact ⟨h.1,z,hz,(D.edge z).mpr ⟨b,hm,hb⟩⟩

theorem traced (D : Outline P k B) :
    Represented L F (disk L F f P) k B := by
  let E := coords L F
  refine ⟨D.cells.map (f.window E),D.walls.map (f.wall E),by simpa using D.size,
    by simpa using D.cost,fun _ => walls_hit F f D (Subset.refl _),fun i => ?_⟩
  rw [whole F f D.closed]
  refine and_congr_left fun _ => and_congr_right fun hi => ?_
  obtain ⟨_,_,hx,hy⟩ := seen F hi
  rw [D.cover]
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,(f.on_window E hx hy b).mpr h⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hb
    exact ⟨c,hm,(f.on_window E hx hy c).mp h⟩

end
end SAP.Contact.Drawing.Pane
