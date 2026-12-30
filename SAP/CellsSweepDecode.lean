/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepRetrieve

@[expose] public section

/-! Generate all name-test data from a pair of boundary vertices. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ}


def response (T : Schedule X m) (l u : ℕ) (s z : Fence ι) (f : FloorTag ι) :=
  (f.id,
    if T.first f.id < l then Signal.initial l u (s.retrieve f.id) else Signal.restrict l u f.head,
    if u < T.last f.id then Signal.final l u (z.retrieve f.id) else Signal.restrict l u f.tail)

def atWindow (T : Schedule X m) (l u : ℕ) (j : ι) := T.first j ≤ u ∧ l ≤ T.last j
instance (T : Schedule X m) (l u : ℕ) (j : ι) : Decidable (atWindow T l u j) := by
  unfold atWindow; infer_instance

def decode (T : Schedule X m) (l u a : ℕ) (g : ℤ) (s z : Fence ι) : Survey ι where
  tall := ((s.tall ∪ z.tall).filter fun f => f.label.v < level a g).image TallTag.id
  floor := ((s.tags ∪ z.tags).filter fun f => f.label.u < level a g ∧ atWindow T l u f.id).image
    (response T l u s z)

def record (T : Schedule X m) (L : Scene ι) (R : ℚ) (w : ι → ℕ) (l u a : ℕ) (g : ℤ) :=
  decode T l u a g (L.gate T R w (cutoff a g) l) (L.gate T R w (cutoff a g) (u+1))

theorem record_mark {j : ι} (h : j ∈ (L.record T R w l u a g).tall) :
    j ∈ L.H ∧ L.v j < level a g := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  obtain ⟨hh,hv⟩ := mem_filter.mp hf
  rcases mem_union.mp hh with h|h <;>
    obtain ⟨i,hi,_,_,rfl⟩ := gate_tall.mp h <;> exact ⟨hi,hv⟩

theorem record_marks (hh : L.High T R l u (level a g)) (hw : L.Witnesses T R w)
    (hA : A ∈ L.H) (he : enters T l u A) (hv : L.v A < level a g) :
    A ∈ (L.record T R w l u a g).tall := by
  obtain ⟨ha,hv'⟩ := hw.tall _ hA
  refine mem_image.mpr ⟨L.tallTag A (w A),mem_filter.mpr ⟨mem_union.mpr ?_,hv⟩,rfl⟩
  rcases hh.excludes (hv'.trans_lt hv) with hl|hu
  · exact .inl (gate_tall.mpr ⟨_,hA,ha.1.trans_lt hl,he.2.1,rfl⟩)
  exact .inr (gate_tall.mpr ⟨_,hA,Nat.lt_succ_iff.mpr he.1,hu.trans_le ha.2,rfl⟩)

theorem record_task {q : ι × Reply × Reply} (h : q ∈ (L.record T R w l u a g).floor) :
    ∃ j ∈ L.F, cutoff a g ≤ X.height j ∧ L.u j < level a g ∧ atWindow T l u j ∧
      response T l u (L.gate T R w (cutoff a g) l) (L.gate T R w (cutoff a g) (u+1))
        (L.floorTag T R j (w j)) = q := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  obtain ⟨hh,hv,he⟩ := mem_filter.mp hf
  rcases mem_union.mp hh with h|h <;>
    obtain ⟨i,hi,rfl⟩ := gate_tags.mp h <;> exact ⟨i,hi.1,hi.2.2.2,hv,he,rfl⟩

theorem record_tasks (hh : L.High T R l u (level a g)) (hw : L.Witnesses T R w)
    (hj : j ∈ L.F) (he : enters T l u j) (hx : cutoff a g ≤ X.height j) (hv : L.u j < level a g) :
    ∃ q ∈ (L.record T R w l u a g).floor, q.1 = j := by
  obtain ⟨ha,hv',_⟩ := hw.floor _ hj
  refine ⟨_,mem_image.mpr ⟨L.floorTag T R j (w j),
    mem_filter.mpr ⟨mem_union.mpr ?_,hv,he.1,he.2.1⟩,rfl⟩,rfl⟩
  rcases hh.excludes (hv'.trans_lt hv) with hl|hu
  · exact .inl (gate_tags.mpr ⟨_,crosses_left hj hx (ha.1.trans_lt hl) he.2.1,rfl⟩)
  exact .inr (gate_tags.mpr ⟨_,crosses_left hj hx
    (Nat.lt_succ_iff.mpr he.1) (hu.trans_le ha.2),rfl⟩)

end Scene
end SAP.Quantitative.Saturation
