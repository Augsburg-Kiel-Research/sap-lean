/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Pane

@[expose] public section

namespace SAP.Contact.Drawing.Pane
open Dissection Finset
noncomputable section
open scoped Classical

variable {α : Type} [DecidableEq α] (L : List α) (F : α → Pane) (f : Axis)

def coords := L.toFinset.biUnion fun i =>
  ((F i).rect).ends ∪ ((F i).post).ends ∪ ((F i).mark).ends

def loc (i : α) : Point := (f.map ((F i).x),f.map ((F i).y))

def picture (i : α) : Set Point :=
  (f.cell ((F i).rect)).box ∪ (f.cell ((F i).post)).box

def disk (P : Set Point) : Disk α :=
  ⟨L.toFinset.filter (fun i => picture F f i ⊆ interior P),
    L.toFinset.filter (fun i => ∃ z ∈ picture F f i, z ∈ frontier P),
    disjoint_left.mpr fun _ h h' => by
      obtain ⟨z,hz,hb⟩ := (mem_filter.mp h').2
      exact hb.2 ((mem_filter.mp h).2 hz)⟩

variable {L} {i : α}

theorem seen (h : i ∈ L) :
    ((F i).rect).ends ⊆ coords L F ∧ ((F i).post).ends ⊆ coords L F ∧
    (F i).x ∈ coords L F ∧ (F i).y ∈ coords L F := by
  have sub : ((F i).rect).ends ∪ ((F i).post).ends ∪ ((F i).mark).ends ⊆ coords L F :=
    fun a ha => mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr h,ha⟩
  exact ⟨(subset_union_left.trans subset_union_left).trans sub,
    (subset_union_right.trans subset_union_left).trans sub,
    sub (mem_union_right _ (by simp [mark,Window.ends,singletonSpan])),
    sub (mem_union_right _ (by simp [mark,Window.ends,singletonSpan]))⟩

omit [DecidableEq α] in
theorem point_iff (i : α) (x y : ℚ) :
    (f.map x,f.map y) ∈ picture F f i ↔ (F i).on x y := by
  simp only [picture,Set.mem_union,f.point,on]

omit [DecidableEq α] in
theorem picture_mem (i : α) : loc F f i ∈ picture F f i :=
  (point_iff F f i _ _).mpr (.inr (F i).bar)

omit [DecidableEq α] in
theorem connected (i : α) : IsPreconnected (picture F f i) := by
  apply IsPreconnected.union (loc F f i)
  · exact f.point.mpr (F i).body
  · exact f.point.mpr (F i).bar
  · exact isPreconnected_Icc.prod isPreconnected_Icc
  · exact isPreconnected_Icc.prod isPreconnected_Icc

theorem true_hit {E : Finset ℚ} (he : coords L F ⊆ E) (h : i ∈ L)
    {b : Cell} (hb : b.flat) :
    hits L F (f.wall E b) i ↔ ∃ z ∈ picture F f i, z ∈ b.box := by
  have rt := f.wall_hit E hb ((seen F h).1.trans he)
  have pt := f.wall_hit E hb ((seen F h).2.1.trans he)
  constructor
  · rintro ⟨_,x,y,hw,hs⟩
    rw [← point_iff F f i] at hs
    rcases hs with hs|hs
    · obtain ⟨z,hz,hp⟩ := rt.mp ⟨x,y,hw,f.point.mp hs⟩
      exact ⟨z,.inl hp,hz⟩
    · obtain ⟨z,hz,hp⟩ := pt.mp ⟨x,y,hw,f.point.mp hs⟩
      exact ⟨z,.inr hp,hz⟩
  · rintro ⟨z,hp|hp,hz⟩
    · obtain ⟨x,y,hw,hs⟩ := rt.mpr ⟨z,hz,hp⟩
      exact ⟨h,x,y,hw,(point_iff F f i x y).mp (.inl (f.point.mpr hs))⟩
    · obtain ⟨x,y,hw,hs⟩ := pt.mpr ⟨z,hz,hp⟩
      exact ⟨h,x,y,hw,(point_iff F f i x y).mp (.inr (f.point.mpr hs))⟩

end
end SAP.Contact.Drawing.Pane
