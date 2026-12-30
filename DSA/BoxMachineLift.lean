/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineHull
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Boxing hulls and looking up the color of a child

The unit procedure works on hulls with fresh tags. Each tag points
back to the list of original records. No extra nesting is carried
from one level to the next.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def families (p : (ℕ × ℕ) × Cells) : List Cells :=
  (unit (p.1,labels p.2)).map (fun f => f.map (fun h => p.2.getD h.2 []))

def owner (gs : Cells) (i : Item) := (gs.filter fun l => decide (i ∈ l)).headD []

def hue (gs : Cells) (i : Item) := read (draw ([],labels gs)) (label gs (owner gs i))

theorem families_time : ComputableInPolyTime families (encProd paramsCode boxesCode)
    (encList boxesCode) := by
  have he := listGetDWithInput (fst boxesCode itemCode) (snd boxesCode itemCode).snd' []
  have hg := snd paramsCode boxesCode
  exact mapWith (mapWith he (fst boxesCode (encList itemCode)) (snd _ _)) hg
    (unit_time.comp ((fst _ _).prod (labels_time.comp hg)))

theorem owner_time : ComputableInPolyTime (fun p : Cells × Item => owner p.1 p.2)
    (encProd boxesCode itemCode) (encList itemCode) :=
  listHeadDWithInput (filterWith (decide_mem (snd _ _) (fst _ _)) (snd _ _) (fst _ _)) (const [])

theorem hue_time : ComputableInPolyTime (fun p : Cells × Item => hue p.1 p.2)
    (encProd boxesCode itemCode) encUnary := by
  have hg := fst boxesCode itemCode
  exact read_time.comp ((draw_time.comp ((const []).prod (labels_time.comp hg))).prod
    (label_time.comp (hg.prod owner_time)))

theorem hue_le (gs : Cells) (i : Item) : hue gs i ≤ gs.length := by
  simpa [hue,labels] using draw_bound [] (labels gs) (label gs (owner gs i))

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ)
    {b s : ℕ} (gs : List (List ι)) (i : ι)

theorem families_eq (hb : 0 < b) (hs : 0 < s) :
    families ((b,s),encode X tag gs) =
      (Box.Algorithm.unit (Box.onHulls X) b s gs).map (encode X tag) := by
  obtain ⟨t,ht⟩ := tag_exists tag gs
  unfold families
  dsimp only
  rw [labels_eq X tag ht, unit_spec _ _ _ hb hs,List.map_map]
  apply List.map_congr_left
  intro f hf
  dsimp only [Function.comp_apply,encode]
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  have hm := (Box.Algorithm.unit_spec (Box.onHulls X) hb hs gs).perm.mem_iff.mp
    (List.mem_flatten.mpr ⟨f,hf,hl⟩)
  have hlt := List.idxOf_lt_length_iff.mpr hm
  change (gs.map _).getD (t l) [] = _
  rw [ht l hm,List.getD_eq_getElem _ _ (by simpa using hlt),List.getElem_map,
    List.getElem_idxOf]

def container (gs : List (List ι)) (i : ι) :=
  Box.Algorithm.first (fun g => decide (i ∈ g)) gs []

theorem container_spec (hi : i ∈ gs.flatten) : container gs i ∈ gs ∧ i ∈ container gs i := by
  obtain ⟨l,hl,hil⟩ := List.mem_flatten.mp hi
  have hh := Box.Algorithm.first_spec (xs := gs) (p := fun g => decide (i ∈ g))
    [] ⟨l,hl,decide_eq_true hil⟩
  exact ⟨hh.1,of_decide_eq_true hh.2⟩

omit [DecidableEq ι] in
theorem mem_eq (l : List ι) : item X tag i ∈ l.map (item X tag) ↔ i ∈ l := by
  simp [List.mem_map,(item_inj X tag).eq_iff]

theorem owner_eq :
    owner (encode X tag gs) (item X tag i) = (container gs i).map (item X tag) := by
  have he : (fun l : List Item => decide (item X tag i ∈ l)) ∘ (List.map (item X tag)) =
      (fun l => decide (i ∈ l)) := by
    funext l
    simp [mem_eq]
  rw [owner,List.headD_eq_head?_getD,List.head?_filter,encode,List.find?_map,he,
    container,Box.Algorithm.first]
  cases gs.find? (fun l => decide (i ∈ l)) <;> rfl

theorem hue_eq (hi : i ∈ gs.flatten) :
    hue (encode X tag gs) (item X tag i) =
      Box.Algorithm.color (Box.onHulls X) ∅ gs (container gs i) := by
  obtain ⟨t,ht⟩ := tag_exists tag gs
  have hm := (container_spec gs i hi).1
  rw [hue,owner_eq,labels_eq X tag ht,label_eq X tag ht _ hm]
  simpa using read_spec (draw_spec (Box.onHulls X) t gs []) hm

end DSA.Machine.Boxing.Layers
