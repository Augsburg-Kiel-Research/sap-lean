/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepDuration

@[expose] public section

/-! From local checks to a full physical path. All selected frames coincide with the canonical stream. -/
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

namespace Wired
variable (h : Wired T R M q L w)
include h

variable (hp : L.Physical X R) (hr : 0 ≤ R)
include hp hr
open Signal


theorem crossing_eq (ht : t < m) (hf : f ∈ (q t).floor) :
    f = L.crossing T R f.tag.id (w f.tag.id) t := by
  obtain ⟨hl,hu⟩ := h.registers hp hr ht hf
  obtain ⟨_,he,hw⟩ := h.floor_here _ ht _ hf
  dsimp only [crossing,floorTag]
  rw [←hl,←hu,←he,←hw,←h.birth hp hr ht hf,←h.death hp hr ht hf,
    ←h.head_eq hp hr ht hf,←h.tail_eq hp hr ht hf]

theorem floor_eq (ht : t < m) : (q t).floor = (L.stream T R w t).floor := by
  ext f
  constructor
  · intro hf
    have hh := ((h.check ht).floor _ hf).active
    rw [h.date ht,h.birth hp hr ht hf,h.death hp hr ht hf] at hh
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨(h.floor_here _ ht _ hf).1,hh⟩,(h.crossing_eq hp hr ht hf).symm⟩
  intro hf
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨s,hs,z,hz,rfl⟩ := h.floor_used _ hj
  obtain ⟨f,hf,he⟩ := h.floor (Nat.zero_le _) (Nat.le_sub_one_of_lt hs) hz
    (Nat.zero_le _) (Nat.le_sub_one_of_lt ht) (by rw [h.birth hp hr hs hz]; exact hj'.1)
    (by rw [h.death hp hr hs hz]; exact hj'.2)
  rw [←he,←h.crossing_eq hp hr ht hf]
  exact hf

omit hp hr in
theorem tall_eq (ht : t < m) : (q t).tall = (L.stream T R w t).tall := by
  ext d
  constructor
  · intro hd
    obtain ⟨ha,he⟩ := h.tall_here _ ht _ hd
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ha.1,ha.2⟩,he⟩
  intro hd
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hd
  exact h.have_tall (mem_filter.mp hA)

theorem canonical (ht : t < m) : q t = L.stream T R w t := by
  have he : q t = Frame.mk (q t).t (q t).previous (q t).reading (q t).following
      (q t).slack (q t).tall (q t).floor := rfl
  exact he.trans (by
    rw [h.date ht,h.previous_eq hp hr ht,h.reading_eq hp hr ht,h.following_eq hp hr ht,
      h.slack_eq ht,h.tall_eq ht,h.floor_eq hp hr ht]
    rfl)

end Wired

end Scene
end SAP.Quantitative.Saturation
