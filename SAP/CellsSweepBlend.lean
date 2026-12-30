/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepExchange

@[expose] public section

/-! Reconstruction commutes with both boundary cuts. The restored panel has exactly its requested outer vertices. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}

variable {q : ℕ → Frame ι} {s : ℕ} {v : FloorTag ι}

variable {p : Frame ι} {J : Finset (Crossing ι)}


variable {c y : ℚ}

def Fence.blend (X : Instance ι) (c : ℚ) (p b : Fence ι) :=
  { b with floor := b.floor ∪ p.floor.filter fun o => X.height o.tag.id < c }

theorem Fence.blend_visible (X : Instance ι) (c : ℚ) (p : Fence ι) :
    p.blend X c (p.visible X c) = p := by
  have he : (p.floor.filter fun f => c ≤ X.height f.tag.id) ∪
      (p.floor.filter fun f => X.height f.tag.id < c) = p.floor := by
    ext f
    simp only [mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h => (le_or_gt c (X.height f.tag.id)).imp
      (fun he => ⟨h,he⟩) (fun he => ⟨h,he⟩)⟩
  dsimp only [blend,visible]
  rw [he]

theorem gate_visible (hx : x ≤ c) :
    (L.gate T R w x t).visible X c = L.gate T R w c t := by
  unfold gate Fence.visible
  erw [Finset.filter_filter]
  congr 1
  ext f
  erw [mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.trans h.2,h.2⟩⟩

theorem projection_visible (hx : x ≤ c) :
    (L.projection T R w x t).visible X c = L.projection T R w c t := by
  unfold projection Frame.visible
  erw [Finset.filter_filter]
  congr 1
  ext f
  erw [mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.trans h.2,h.2⟩⟩

theorem restore_start (hd : e.t = p.t)
    (hj : ∀ f, f ∈ J ↔ f ∈ p.floor ∧ X.height f.tag.id < c) :
    (e.restore J).src T = (p.src T).blend X c (e.src T) := by
  dsimp only [Frame.restore,Frame.src,Fence.blend]
  erw [Finset.filter_union,Finset.image_union,Finset.filter_image]
  congr 3
  ext f
  erw [mem_filter,mem_filter,mem_filter]
  simp only [hj,Crossing.src,hd]
  tauto

theorem restore_stop (hd : e.t = p.t)
    (hj : ∀ f, f ∈ J ↔ f ∈ p.floor ∧ X.height f.tag.id < c) :
    (e.restore J).dst T = (p.dst T).blend X c (e.dst T) := by
  dsimp only [Frame.restore,Frame.dst,Fence.blend]
  erw [Finset.filter_union,Finset.image_union,Finset.filter_image]
  congr 3
  ext f
  erw [mem_filter,mem_filter,mem_filter]
  simp only [hj,Crossing.dst,hd]
  tauto

end Scene
end SAP.Quantitative.Saturation
