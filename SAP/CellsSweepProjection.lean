/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepAnswer

@[expose] public section

/-! Pruning a stream to visible labels commutes with both boundary maps. Ordinary slots and both exposed cuts have bounded size. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ}


variable {x : ℚ}

theorem projection_src (T : Schedule X m) (x : ℚ) (e : Frame ι) :
    (e.visible X x).src T = (e.src T).visible X x := by
  rw [Frame.visible,Frame.src,Frame.src,Fence.visible]
  erw [Finset.filter_image]
  congr 2
  ext f
  erw [mem_filter,mem_filter,mem_filter,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem projection_dst (T : Schedule X m) (x : ℚ) (e : Frame ι) :
    (e.visible X x).dst T = (e.dst T).visible X x := by
  rw [Frame.visible,Frame.dst,Frame.dst,Fence.visible]
  erw [Finset.filter_image]
  congr 2
  ext f
  erw [mem_filter,mem_filter,mem_filter,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

def projection (T : Schedule X m) (L : Scene ι) (R : ℚ) (w : ι → ℕ) (x : ℚ) (t : ℕ) :=
  (L.stream T R w t).visible X x

theorem projection_start : (L.projection T R w x t).src T = L.gate T R w x t := by
  rw [projection,projection_src,stream_src]; rfl

theorem projection_stop : (L.projection T R w x t).dst T = L.gate T R w x (t+1) := by
  rw [projection,projection_dst,stream_dst]; rfl

theorem projection_tall {a : TallTag ι} : a ∈ (L.projection T R w x t).tall ↔
    ∃ i, L.TallAt T t i ∧ L.tallTag i (w i) = a := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact ⟨i,mem_filter.mp hi,he⟩
  rintro ⟨i,hi,rfl⟩
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi.1,hi.2⟩,rfl⟩

theorem projection_floor {f : Crossing ι} : f ∈ (L.projection T R w x t).floor ↔
    ∃ j ∈ L.F, L.extended T R j t ∧ x ≤ X.height j ∧ L.crossing T R j (w j) t = f := by
  constructor
  · intro h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,hx,rfl⟩
  rintro ⟨j,hj,h',hx,rfl⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,h'⟩,rfl⟩,hx⟩



theorem projection_tall_size (h : L.Feasible X R) : (L.projection T R w x t).tall.card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := projection_tall.mp ha
  obtain ⟨j,hj,rfl⟩ := projection_tall.mp hb
  rw [hi.eq h hj]

theorem projection_size (w : ι → ℕ) (h : L.Physical X R) (hr : 0 ≤ R)
    (ht : L.slack T R t < level a (g+1)) :
    (L.projection T R w (cutoff a g) t).floor.card ≤ 3 * ((budget+1)*budget) := by
  let f (i) := L.crossing T R i (w i) t
  have hh : (L.projection T R w (cutoff a g) t).floor ⊆
      (L.probes T R t (cutoff a g) (level a (g+1))).image f := by
    intro z hz
    obtain ⟨j,hj,h',hx,rfl⟩ := projection_floor.mp hz
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hj,h'.probe,hx,(h'.least h hr hj).trans_lt ht⟩,rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans (probe_bound T h hr t a g))

end Scene
end SAP.Quantitative.Saturation
