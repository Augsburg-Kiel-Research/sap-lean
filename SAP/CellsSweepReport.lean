/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepProjection

@[expose] public section

/-! Both sides read their cell flags from projected frames. No hidden name or higher interior placement is inspected. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ}


def Frame.current (T : Schedule X m) (y : ℚ) (e : Frame ι) :=
  (e.floor.filter fun f => Here T f.tag.id e.t ∧ f.tag.label.u < y).image
    fun f => f.tag.id

def Frame.isOpen (T : Schedule X m) (d : Bool) (y : ℚ) (e : Frame ι) (p : Cell) :=
  (∀ a ∈ e.tall, a.label.v < y →
    mesh.right p.2 ≤ if p.1 = d then a.label.main else r X a.id - a.label.main) ∧
  (p.1 = d → ∀ f ∈ e.floor, Here T f.tag.id e.t → f.tag.label.u < y →
    mesh.right p.2 ≤ f.tag.label.bottom ∨ f.tag.label.edge ≤ mesh.left p.2)

instance (T : Schedule X m) (d : Bool) (y : ℚ) (e : Frame ι) (p : Cell) :
    Decidable (e.isOpen T d y p) := by unfold Frame.isOpen; infer_instance

theorem projection_current {x y : ℚ} : (L.projection T R w x t).current T y =
    L.visible T t x y := by
  ext i
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨hh,hj,hv⟩ := mem_filter.mp hf
    obtain ⟨j,hj',_,hx,rfl⟩ := projection_floor.mp hh
    exact mem_filter.mpr ⟨hj',hj,hx,hv⟩
  intro hi
  obtain ⟨hi,hh,hx,hv⟩ := mem_filter.mp hi
  have he : L.crossing T R i (w i) t ∈ (L.projection T R w x t).floor := projection_floor.mpr ⟨i,hi,extended_here L R hh,hx,rfl⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨he,hh,hv⟩,rfl⟩

theorem projection_open {p : Cell} :
    (L.projection T R w (cutoff a g) t).isOpen T L.a (level a (g+1)) p ↔
      L.Offer T a g t p := by
  constructor
  · rintro ⟨ha,hf⟩
    constructor
    · intro A hA
      obtain ⟨hA,ht,hv⟩ := mem_filter.mp hA
      exact ha _ (projection_tall.mpr ⟨A,⟨hA,ht⟩,rfl⟩) hv
    intro he j hj
    obtain ⟨hj,ht,hx,hu⟩ := mem_filter.mp hj
    exact hf he _ (projection_floor.mpr ⟨j,hj,extended_here L R ht,hx,rfl⟩) ht hu
  rintro ⟨ha,hf⟩
  constructor
  · intro z hz hv
    obtain ⟨A,hA,rfl⟩ := projection_tall.mp hz
    exact ha A (mem_filter.mpr ⟨hA.1,hA.2,hv⟩)
  intro he f h' ht hu
  obtain ⟨j,hj,_,hx,rfl⟩ := projection_floor.mp h'
  exact hf he _ (mem_filter.mpr ⟨hj,ht,hx,hu⟩)

def Frame.notify (T : Schedule X m) (y : ℚ) (e : Frame ι) (b : Option (Block ι)) : Entry ι :=
  ⟨b,e.current T y⟩

theorem notify_sound {b : Option (Block ι)} (hn : L.Next T R u a g t b) :
    ((L.projection T R w (cutoff a g) t).notify T (level a (g+1)) b).Sound T L R u a g t :=
  ⟨hn,projection_current⟩

end Scene
end SAP.Quantitative.Saturation
