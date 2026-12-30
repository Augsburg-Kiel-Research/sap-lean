/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.DivisionPlan

@[expose] public section

/-! A rational payment segment may be viewed as a closed real box of
zero width or height. For disjointness we only need the maximum of
two lower endpoints in each coordinate. -/
namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))

abbrev Items (X : Instance ι) := Bands.Segment (Place X)

structure Ink (F : Finset (Items X)) where
  win : Items X → Window
  on : ∀ e ∈ F, ∀ x y, covers L tag x y e ↔ (win e).on x y
  post_eq : ∀ i, Sum.inl i ∈ F → win (.inl i) = post L tag i
  unique : ∀ e ∈ F, ∀ d ∈ F, ∀ x y, covers L tag x y e → covers L tag x y d → e = d

variable {L tag} {F : Finset (Items X)}

theorem ink (h : Segments L tag F) : Nonempty (Ink L tag F) := by
  have covers' (e : Items X) : ∃ w : Window, e ∈ F →
      (∀ x y, covers L tag x y e ↔ w.on x y) ∧
        ∀ i, e = Sum.inl i → w = post L tag i := by
    by_cases he : e ∈ F
    · obtain ⟨w,hw⟩ := h.1 _ he
      rcases e with i|u
      · have ht : w.on w.box.x.lo w.box.y.lo := (w.box_on _ _).mp
          ⟨⟨le_rfl,w.box.x.valid⟩,le_rfl,w.box.y.valid⟩
        obtain ⟨hi,_⟩ := (hw _ _).mpr ht
        refine ⟨post L tag i,fun _ => ⟨?_,fun j e => by rw [Sum.inl.inj e]⟩⟩
        intro x y
        rw [post,dite_eq_left hi]
        change (∃ h : i ∈ L, OnBar tag h x y) ↔ _
        constructor
        · rintro ⟨_,h,k⟩
          exact ⟨single.mpr h.symm,k⟩
        · rintro ⟨h,k⟩
          exact ⟨hi,(single.mp h).symm,k⟩
      · exact ⟨w.box,fun _ => ⟨fun x y => (hw x y).trans (w.box_on x y).symm,
          fun _ e => nomatch e⟩⟩
    · exact ⟨⟨singletonSpan 0,singletonSpan 0⟩,fun k => (he k).elim⟩
  choose v hv using covers'
  exact ⟨v,fun e he => (hv e he).1,fun i hi => (hv _ hi).2 i rfl,h.2⟩

namespace Ink
variable (I : Ink L tag F) (f : Axis)

def coords := Drawing.coords L tag ∪ F.biUnion fun e => (I.win e).ends

theorem sub : Drawing.coords L tag ⊆ I.coords := subset_union_left

def region (e : Items X) := (f.cell (I.win e)).box

theorem apart {e d : Items X} (he : e ∈ F) (hd : d ∈ F) {z : Point}
    (h : z ∈ I.region f e) (k : z ∈ I.region f d) : e = d := by
  let a := I.win e
  let b := I.win d
  apply I.unique _ he _ hd (max a.x.lo b.x.lo) (max a.y.lo b.y.lo)
  · apply (I.on _ he _ _).mpr
    exact ⟨⟨le_max_left _ _,max_le a.x.valid (f.strict.le_iff_le.mp (k.1.1.trans h.1.2))⟩,
      le_max_left _ _,max_le a.y.valid (f.strict.le_iff_le.mp (k.2.1.trans h.2.2))⟩
  · apply (I.on _ hd _ _).mpr
    exact ⟨⟨le_max_right _ _,max_le (f.strict.le_iff_le.mp (h.1.1.trans k.1.2)) b.x.valid⟩,
      le_max_right _ _,max_le (f.strict.le_iff_le.mp (h.2.1.trans k.2.2)) b.y.valid⟩

theorem bar_sub {i : Place X} (hi : Sum.inl i ∈ F) :
    I.region f (.inl i) ⊆ picture L tag f i := by
  rw [region,I.post_eq i hi]
  exact Set.subset_union_right

end Ink
end
end SAP.Contact.Drawing
