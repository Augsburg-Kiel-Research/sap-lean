/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepStream

@[expose] public section

/-! Recover the nearest-slot registers and labels solely from the current boundary vertex. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

variable [DecidableEq ι] {w : ι → ℕ} {x : ℚ}

def Fence.tags (q : Fence ι) := q.floor.image Ongoing.tag

def Fence.stored (q : Fence ι) (j : ι) := q.floor.filter fun f => f.tag.id = j

def Fence.retrieve (q : Fence ι) (j : ι) : Reply :=
  ⟨(q.stored j).sup (α := WithBot ℕ) fun f => (f.state.left : WithBot ℕ), (q.stored j).sup (α := WithBot ℕ) fun f => (f.state.right : WithBot ℕ)⟩

def gate (T : Schedule X m) (L : Scene ι) (R : ℚ) (w : ι → ℕ) (x : ℚ) (t : ℕ) :=
  (L.fence T R w t).visible X x

def token (T : Schedule X m) (L : Scene ι) (R : ℚ) (w : ι → ℕ) (j : ι) (t : ℕ) : Ongoing ι :=
  ⟨L.floorTag T R j (w j),Signal.scan (L.Qualifier T R j) m t⟩

def crosses (T : Schedule X m) (L : Scene ι) (R x : ℚ) (j : ι) (t : ℕ) :=
  j ∈ L.F ∧ L.firstSlot T R j < t ∧ t < L.afterSlot T R j ∧ x ≤ X.height j

theorem gate_tall {a : TallTag ι} : a ∈ (L.gate T R w x t).tall ↔
    ∃ i ∈ L.H, T.first i < t ∧ t ≤ T.last i ∧ L.tallTag i (w i) = a := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    obtain ⟨hh,h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨i,hh,h₁,h₂,he⟩
  rintro ⟨i,hh,h₁,h₂,rfl⟩
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hh,h₁,h₂⟩,rfl⟩

theorem gate_floor {f : Ongoing ι} : f ∈ (L.gate T R w x t).floor ↔
    ∃ j, L.crosses T R x j t ∧ L.token T R w j t = f := by
  constructor
  · intro h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hh,h₁,h₂⟩ := mem_filter.mp hj
    exact ⟨j,⟨hh,h₁,h₂,hx⟩,rfl⟩
  rintro ⟨j,⟨hh,h₁,h₂,hx⟩,rfl⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨hh,h₁,h₂⟩,rfl⟩,hx⟩

theorem gate_tags {f : FloorTag ι} : f ∈ (L.gate T R w x t).tags ↔
    ∃ j, L.crosses T R x j t ∧ L.floorTag T R j (w j) = f := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := gate_floor.mp hf
    exact ⟨j,hj,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact mem_image.mpr ⟨_,gate_floor.mpr ⟨j,hj,rfl⟩,rfl⟩

theorem retrieve (h : L.crosses T R x j t) :
    (L.gate T R w x t).retrieve j = Signal.scan (L.Qualifier T R j) m t := by
  have he : (L.gate T R w x t).stored j = {L.token T R w j t} := by
    ext f
    rw [Fence.stored,mem_filter,mem_singleton,gate_floor]
    constructor
    · rintro ⟨⟨k,_,rfl⟩,hk⟩
      change k = j at hk
      rw [hk]
    rintro rfl
    exact ⟨⟨j,h,rfl⟩,rfl⟩
  erw [Fence.retrieve,he,sup_singleton,sup_singleton]
  rfl

omit [DecidableEq ι] in
theorem crosses_left (hj : j ∈ L.F) (hx : x ≤ X.height j)
    (hl : T.first j < t) (hu : t ≤ T.last j) : L.crosses T R x j t :=
  ⟨hj,(start_spec (Signal.correct _ m (T.first j))).1.trans_lt hl,
    hu.trans_lt (show T.last j < L.afterSlot T R j from (stop_spec
      (show T.last j+1 ≤ m from T.ends j) (Signal.correct _ _ _)).1),hx⟩

end Scene
end SAP.Quantitative.Saturation
