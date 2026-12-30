/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Outline

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    {L : List (Place X)} (tag : ι ↪ Fin (Fintype.card ι)) (f : Axis)
    {P Q : Set Point} {U : Finset (Set Point)}

structure Division (P : Set Point) (U : Finset (Set Point)) : Prop where
  closed : ∀ Q ∈ U, IsClosed Q
  sub : ∀ Q ∈ U, Q ⊆ P
  cover : ∀ z ∈ P, ∃ Q ∈ U, z ∈ Q
  apart : (U : Set (Set Point)).PairwiseDisjoint interior

theorem Division.split (D : Division P U) (hc : Clocks L) :
    Split L tag (disk L tag f P) (U.image (disk L tag f)) := by
  constructor
  · intro d hd i hi
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨h,k⟩ := (inside_iff tag f).mp hi
    exact (inside_iff tag f).mpr ⟨h,k.trans (interior_mono (D.sub Q hq))⟩
  · intro d hd i hi
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hd
    exact ((inside_iff tag f).mp hi).1
  · intro d hd i hi j hj hn ht
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
    have hh := (side tag f hc (D.closed Q hq) hj ht).resolve_left hn
    intro hm hl x y hx hy
    exact hh ((point_iff tag f hm _ _).mpr hx)
      (interior_subset (((inside_iff tag f).mp hi).2 ((point_iff tag f hl _ _).mpr hy)))
  · intro d hd e he ne i hi j hj
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨R,hr,rfl⟩ := mem_image.mp he
    have dis := Set.disjoint_left.mp (D.apart hq hr (fun e => ne (congrArg (disk L tag f) e)))
    obtain ⟨hi,h⟩ := (inside_iff tag f).mp hi
    obtain ⟨hj,k⟩ := (inside_iff tag f).mp hj
    constructor
    · rintro rfl
      exact dis (h (picture_mem tag f hi)) (k (picture_mem tag f hi))
    · intro hm hl x y hx hy
      exact dis (h ((point_iff tag f hm x y).mpr hx)) (k ((point_iff tag f hl x y).mpr hy))

theorem Division.hit (D : Division P U) (hc : Clocks L)
    {i : Place X} (hi : i ∈ (disk L tag f P).inside)
    (out : i ∉ (U.image (disk L tag f)).biUnion Disk.inside) :
    ∃ Q ∈ U, i ∈ (disk L tag f Q).boundary := by
  obtain ⟨h,k⟩ := (inside_iff tag f).mp hi
  obtain ⟨Q,hq,hz⟩ := D.cover _ (interior_subset (k (picture_mem tag f h)))
  refine ⟨Q,hq,?_⟩
  by_contra hb
  exact out (mem_biUnion.mpr ⟨_,mem_image_of_mem _ hq,
    (whole tag f hc (D.closed Q hq)).mpr ⟨⟨h,hz⟩,hb⟩⟩)

theorem at_frame (h : ∀ i ∈ L, picture L tag f i ⊆ interior P) :
    disk L tag f P = frame L := by
  have inside : (disk L tag f P).inside = L.toFinset := by
    ext i
    rw [inside_iff,List.mem_toFinset]
    exact and_iff_left_of_imp (h i)
  have bd : (disk L tag f P).boundary = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have mem := ((boundary_iff tag f).mp hi).1
    exact disjoint_left.mp (disk L tag f P).disjoint (inside.symm ▸ List.mem_toFinset.mpr mem) hi
  generalize disk L tag f P = d at inside bd ⊢
  cases d
  simp only [frame] at inside bd ⊢
  subst_vars
  rfl

end
end SAP.Contact.Drawing
