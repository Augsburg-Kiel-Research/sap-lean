/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RealWindows
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι)) (f : Axis)

def coords := L.toFinset.biUnion fun i =>
  (rect L tag i).ends ∪ (post L tag i).ends ∪ (mark tag i).ends

def loc (i : Place X) : Point := (f.map (time tag i),f.map (center i))

def picture (i : Place X) : Set Point :=
  (f.cell (rect L tag i)).box ∪ (f.cell (post L tag i)).box

def disk (P : Set Point) : Disk (Place X) :=
  ⟨L.toFinset.filter (fun i => picture L tag f i ⊆ interior P),
    L.toFinset.filter (fun i => ∃ z ∈ picture L tag f i, z ∈ frontier P),
    disjoint_left.mpr fun _ h h' => by
      obtain ⟨z,hz,hb⟩ := (mem_filter.mp h').2
      exact hb.2 ((mem_filter.mp h).2 hz)⟩

variable {L} {i : Place X}

theorem seen (h : i ∈ L) :
    (rect L tag i).ends ⊆ coords L tag ∧ (post L tag i).ends ⊆ coords L tag ∧
    time tag i ∈ coords L tag ∧ center i ∈ coords L tag := by
  have sub : (rect L tag i).ends ∪ (post L tag i).ends ∪ (mark tag i).ends ⊆ coords L tag :=
    fun a ha => mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr h,ha⟩
  exact ⟨(subset_union_left.trans subset_union_left).trans sub,
    (subset_union_right.trans subset_union_left).trans sub,
    sub (mem_union_right _ (by simp [mark,Window.ends,singletonSpan])),
    sub (mem_union_right _ (by simp [mark,Window.ends,singletonSpan]))⟩

theorem point_iff (h : i ∈ L) (x y : ℚ) :
    (f.map x,f.map y) ∈ picture L tag f i ↔ Shape tag h x y := by
  simp only [picture,Set.mem_union,f.point,rect,post,dite_eq_left h,Window.on,single,
    Shape,At,OnBar,eq_comm]

theorem picture_mem (h : i ∈ L) : loc tag f i ∈ picture L tag f i :=
  (point_iff tag f h _ _).mpr (.inr ⟨rfl,contains _ (middle h)⟩)

theorem connected (h : i ∈ L) (start : ∃ k, i.val.2.2 = X.start k) :
    IsPreconnected (picture L tag f i) := by
  apply IsPreconnected.union (loc tag f i)
  · rw [loc,f.point,rect,dite_eq_left h]
    exact ⟨private_slot tag start,middle h⟩
  · rw [loc,f.point,post,dite_eq_left h]
    exact ⟨(single).mpr rfl,contains _ (middle h)⟩
  · exact isPreconnected_Icc.prod isPreconnected_Icc
  · exact isPreconnected_Icc.prod isPreconnected_Icc

theorem true_hit {E : Finset ℚ} (he : coords L tag ⊆ E) (h : i ∈ L)
    {b : Cell} (hb : b.flat) :
    hits L tag (f.wall E b) i ↔ ∃ z ∈ picture L tag f i, z ∈ b.box := by
  have rt := f.wall_hit E hb ((seen tag h).1.trans he)
  have pt := f.wall_hit E hb ((seen tag h).2.1.trans he)
  constructor
  · rintro ⟨_,x,y,hw,hs⟩
    rw [← point_iff tag f h] at hs
    rcases hs with hs|hs
    · obtain ⟨z,hz,hp⟩ := rt.mp ⟨x,y,hw,f.point.mp hs⟩
      exact ⟨z,.inl hp,hz⟩
    · obtain ⟨z,hz,hp⟩ := pt.mp ⟨x,y,hw,f.point.mp hs⟩
      exact ⟨z,.inr hp,hz⟩
  · rintro ⟨z,hp|hp,hz⟩
    · obtain ⟨x,y,hw,hs⟩ := rt.mpr ⟨z,hz,hp⟩
      exact ⟨h,x,y,hw,(point_iff tag f h x y).mp (.inl (f.point.mpr hs))⟩
    · obtain ⟨x,y,hw,hs⟩ := pt.mpr ⟨z,hz,hp⟩
      exact ⟨h,x,y,hw,(point_iff tag f h x y).mp (.inr (f.point.mpr hs))⟩

end
end SAP.Contact.Drawing
