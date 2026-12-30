/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepProjection

@[expose] public section

/-! On a higher run the two endpoint vertices determine every older task, including its appearance or disappearance inside the run. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ}


def inherited (T : Schedule X m) (s z : Fence ι) (y : ℚ) (t : ℕ) :=
  (s.tall ∪ z.tall).filter fun f => Here T f.id t ∧ f.label.v < y

def older (s z : Fence ι) (y : ℚ) (t : ℕ) :=
  (s.tags ∪ z.tags).filter fun f => f.birth ≤ t ∧ t < f.death ∧ f.label.u < y

variable {x y : ℚ}

theorem inherited_tall (hh : L.High T R l u y) (hw : L.Witnesses T R w)
    (hl : l ≤ t) (hu : t ≤ u) {f : TallTag ι} :
    f ∈ inherited T (L.gate T R w x l) (L.gate T R w x (u+1)) y t ↔
      ∃ i, L.TallAt T t i ∧ L.v i < y ∧ L.tallTag i (w i) = f := by
  constructor
  · intro hm
    obtain ⟨hm,hf,hv⟩ := mem_filter.mp hm
    rcases mem_union.mp hm with hm|hm <;>
      obtain ⟨i,hi,_,_,rfl⟩ := gate_tall.mp hm <;> exact ⟨i,⟨hi,hf⟩,hv,rfl⟩
  rintro ⟨i,hi,hv,rfl⟩
  refine mem_filter.mpr ⟨mem_union.mpr ?_,hi.2,hv⟩
  obtain ⟨ha,hv'⟩ := hw.tall _ hi.1
  rcases hh.excludes (hv'.trans_lt hv) with he|he
  · exact .inl (gate_tall.mpr ⟨_,hi.1,ha.1.trans_lt he,hl.trans hi.2.2,rfl⟩)
  exact .inr (gate_tall.mpr ⟨_,hi.1,Nat.lt_succ_iff.mpr (hi.2.1.trans hu),he.trans_le ha.2,rfl⟩)

theorem inherited_floor (hh : L.High T R l u y) (hw : L.Witnesses T R w)
    (hl : l ≤ t) (hu : t ≤ u) {f : FloorTag ι} :
    f ∈ older (L.gate T R w x l) (L.gate T R w x (u+1)) y t ↔
      ∃ j ∈ L.F, L.extended T R j t ∧ x ≤ X.height j ∧ L.u j < y ∧
        L.floorTag T R j (w j) = f := by
  constructor
  · intro hm
    obtain ⟨hm,h₁,h₂,hv⟩ := mem_filter.mp hm
    rcases mem_union.mp hm with hm|hm <;>
      obtain ⟨j,hj,rfl⟩ := gate_tags.mp hm <;> exact ⟨j,hj.1,⟨h₁,h₂⟩,hj.2.2.2,hv,rfl⟩
  rintro ⟨j,hj,he,hx,hu',rfl⟩
  refine mem_filter.mpr ⟨mem_union.mpr ?_,he.1,he.2,hu'⟩
  obtain ⟨ha,hv',_⟩ := hw.floor _ hj
  have h' := extended_here L R ha
  rcases hh.excludes (hv'.trans_lt hu') with h₁|h₂
  · exact .inl (gate_tags.mpr ⟨j,⟨hj,h'.1.trans_lt h₁,hl.trans_lt he.2,hx⟩,rfl⟩)
  exact .inr (gate_tags.mpr ⟨j,⟨hj,Nat.lt_succ_iff.mpr (he.1.trans hu),
    (show u+1 ≤ w j from h₂).trans_lt h'.2,hx⟩,rfl⟩)

end Scene
end SAP.Quantitative.Saturation
