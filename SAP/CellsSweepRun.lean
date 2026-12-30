/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepReplay

@[expose] public section

/-! The replacement chain's permissions and arrival flags are computed without seeing the interior of a higher call. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ}


structure Reading (ι : Type) where
  tall : Finset (TallTag ι)
  floor : Finset (FloorTag ι)
deriving DecidableEq

def read (T : Schedule X m) (s z : Fence ι) (y : ℚ) (t : ℕ) : Reading ι :=
  ⟨inherited T s z y t,(older s z y t).filter fun f => Here T f.id t⟩

def Reading.free (X : Instance ι) (d : Bool) (f : Reading ι) (p : Cell) :=
  (∀ a ∈ f.tall, mesh.right p.2 ≤ if p.1 = d then a.label.main else r X a.id - a.label.main) ∧
  (p.1 = d → ∀ j ∈ f.floor,
    mesh.right p.2 ≤ j.label.bottom ∨ j.label.edge ≤ mesh.left p.2)

instance (X : Instance ι) (d : Bool) (f : Reading ι) (p : Cell) :
    Decidable (f.free X d p) := by unfold Reading.free; infer_instance

def Reading.entry (f : Reading ι) (b : Option (Block ι)) : Entry ι :=
  ⟨b,f.floor.image FloorTag.id⟩

def Reading.Good (T : Schedule X m) (L : Scene ι) (a : ℕ) (g : ℤ)
    (t : ℕ) (f : Reading ι) :=
  f.floor.image FloorTag.id = L.visible T t (cutoff a g) (level a (g+1)) ∧
  ∀ p : Cell, f.free X L.a p ↔ L.Offer T a g t p

def replay (T : Schedule X m) (L : Scene ι) (R : ℚ) (w : ι → ℕ) (l u a : ℕ) (g : ℤ) (t : ℕ) :=
  read T (L.gate T R w (cutoff a g) l) (L.gate T R w (cutoff a g) (u+1)) (level a (g+1)) t

theorem replay_floor (hh : L.High T R l u (level a (g+1))) (hw : L.Witnesses T R w)
    (hl : l ≤ t) (hu : t ≤ u) {f : FloorTag ι} :
    f ∈ (L.replay T R w l u a g t).floor ↔
      ∃ j ∈ L.visible T t (cutoff a g) (level a (g+1)), L.floorTag T R j (w j) = f := by
  constructor
  · intro hm
    obtain ⟨ho,ha⟩ := mem_filter.mp hm
    obtain ⟨j,hj,_,hx,he,rfl⟩ := (inherited_floor hh hw hl hu).mp ho
    exact ⟨j,mem_filter.mpr ⟨hj,ha,hx,he⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hj,ha,hx,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(inherited_floor hh hw hl hu).mpr
    ⟨j,hj,extended_here L R ha,hx,he,rfl⟩,ha⟩

theorem replay_good (hh : L.High T R l u (level a (g+1))) (hw : L.Witnesses T R w)
    (hl : l ≤ t) (hu : t ≤ u) :
    (L.replay T R w l u a g t).Good T L a g t := by
  let e := L.replay T R w l u a g t
  have hf (f : FloorTag ι) : f ∈ e.floor ↔ _ := replay_floor hh hw hl hu
  constructor
  · ext j
    constructor
    · intro hj
      obtain ⟨f,hf',rfl⟩ := mem_image.mp hj
      obtain ⟨i,hi,rfl⟩ := (hf _).mp hf'
      exact hi
    intro hj
    exact mem_image.mpr ⟨_,(hf _).mpr ⟨j,hj,rfl⟩,rfl⟩
  intro p
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · intro A hA
      obtain ⟨ha',ht,hv⟩ := mem_filter.mp hA
      exact ha _ ((inherited_tall hh hw hl hu).mpr ⟨A,⟨ha',ht⟩,hv,rfl⟩)
    exact fun hd j hj => hb hd _ ((hf _).mpr ⟨j,hj,rfl⟩)
  rintro ⟨ha,hb⟩
  constructor
  · intro f h'
    obtain ⟨i,hi,hv,rfl⟩ := (inherited_tall hh hw hl hu).mp h'
    exact ha i (mem_filter.mpr ⟨hi.1,hi.2,hv⟩)
  intro hd f h'
  obtain ⟨j,hj,rfl⟩ := (hf _).mp h'
  exact hb hd _ hj

end Scene
end SAP.Quantitative.Saturation
