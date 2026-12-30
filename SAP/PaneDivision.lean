/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PaneOutline

@[expose] public section

namespace SAP.Contact.Drawing.Pane
open Dissection Finset
noncomputable section
open scoped Classical

variable {α : Type} [DecidableEq α] (L : List α) (F : α → Pane)

def Separate (i j : α) := ∀ x y, (F i).on x y → ¬(F j).on x y

structure Split (p : Disk α) (ps : Finset (Disk α)) : Prop where
  inside : ∀ b ∈ ps, b.inside ⊆ p.inside
  full : ∀ b ∈ ps, ∀ i ∈ b.inside, i ∈ L
  outside : ∀ b ∈ ps, ∀ i ∈ b.inside, ∀ j ∈ L, j ∉ b.inside → j ∉ b.boundary →
    Separate F j i
  apart : ∀ b ∈ ps, ∀ c ∈ ps, b ≠ c → ∀ i ∈ b.inside, ∀ j ∈ c.inside,
    i ≠ j ∧ Separate F i j

variable {L} (f : Axis) {P Q : Set Point} {U : Finset (Set Point)}

theorem split (D : Division P U) :
    Split L F (disk L F f P) (U.image (disk L F f)) := by
  constructor
  · intro d hd i hi
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨h,k⟩ := (inside_iff F f).mp hi
    exact (inside_iff F f).mpr ⟨h,k.trans (interior_mono (D.sub Q hq))⟩
  · intro d hd i hi
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hd
    exact ((inside_iff F f).mp hi).1
  · intro d hd i hi j hj hn ht
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
    have hh := (side F f (D.closed Q hq) hj ht).resolve_left hn
    intro x y hx hy
    exact hh ((point_iff F f _ _ _).mpr hx)
      (interior_subset (((inside_iff F f).mp hi).2 ((point_iff F f _ _ _).mpr hy)))
  · intro d hd e he ne i hi j hj
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨R,hr,rfl⟩ := mem_image.mp he
    have dis := Set.disjoint_left.mp (D.apart hq hr (fun e => ne (congrArg (disk L F f) e)))
    obtain ⟨hi,h⟩ := (inside_iff F f).mp hi
    obtain ⟨hj,k⟩ := (inside_iff F f).mp hj
    constructor
    · rintro rfl
      exact dis (h (picture_mem F f i)) (k (picture_mem F f i))
    · intro x y hx hy
      exact dis (h ((point_iff F f _ x y).mpr hx)) (k ((point_iff F f _ x y).mpr hy))

theorem hit (D : Division P U)
    {i : α} (hi : i ∈ (disk L F f P).inside)
    (out : i ∉ (U.image (disk L F f)).biUnion Disk.inside) :
    ∃ Q ∈ U, i ∈ (disk L F f Q).boundary := by
  obtain ⟨h,k⟩ := (inside_iff F f).mp hi
  obtain ⟨Q,hq,hz⟩ := D.cover _ (interior_subset (k (picture_mem F f i)))
  refine ⟨Q,hq,?_⟩
  by_contra hb
  exact out (mem_biUnion.mpr ⟨_,mem_image_of_mem _ hq,
    (whole F f (D.closed Q hq)).mpr ⟨⟨h,hz⟩,hb⟩⟩)

theorem at_frame (h : ∀ i ∈ L, picture F f i ⊆ interior P) :
    disk L F f P = frame L := by
  have inside : (disk L F f P).inside = L.toFinset := by
    ext i
    rw [inside_iff,List.mem_toFinset]
    exact and_iff_left_of_imp (h i)
  have bd : (disk L F f P).boundary = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have mem := ((boundary_iff F f).mp hi).1
    exact disjoint_left.mp (disk L F f P).disjoint (inside.symm ▸ List.mem_toFinset.mpr mem) hi
  generalize disk L F f P = d at inside bd ⊢
  cases d
  simp only [frame] at inside bd ⊢
  subst_vars
  rfl

end
end SAP.Contact.Drawing.Pane
