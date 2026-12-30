/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSize

@[expose] public section

/-! A cut available to a child is a pruned copy of a current cut. Only the two exterior vertices and endpoints of ordinary slots are needed. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


namespace Job
variable (D : Job X m)

def ports : List (Fence ι) :=
  (D.frameList maxActors).flatMap (fun e => [e.src D.T,e.dst D.T]) ++
    D.meters.flatMap (fun o => [⟨none,o,∅,∅⟩,⟨o,none,∅,∅⟩])

def boundary (x : ℚ) := D.ports.map (Fence.visible X x)

theorem portOf {x : ℚ} {p : Fence ι} (hp : p ∈ D.ports)
    (hh : ∀ f ∈ p.floor, x ≤ X.height f.tag.id) : p ∈ D.boundary x := by
  refine List.mem_map.mpr ⟨_,hp,?_⟩
  rw [Fence.visible,filter_true_of_mem hh]

theorem boundary_project {x c : ℚ} {p : Fence ι} (hx : x ≤ c) (hp : p ∈ D.boundary x) :
    p.visible X c ∈ D.boundary c := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  refine List.mem_map.mpr ⟨_,hq,?_⟩
  unfold Fence.visible
  erw [Finset.filter_filter]
  congr 1
  ext f
  erw [mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1,hx.trans h.2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

end Job

namespace Sample
variable (h : Sample D.T D.R D.M L w)
include h

theorem boundary_solo (ho : L.Ordinary D.T D.R (level D.a (g+1)) t) (ha : Scale D x y g)
    (ht : t < m) :
    L.gate D.T D.R w x t ∈ D.boundary x ∧ L.gate D.T D.R w x (t+1) ∈ D.boundary x := by
  let e := L.projection D.T D.R w x t
  have hh : e ∈ D.frameList maxActors := h.frame_list ht (h.size ho ha)
  constructor
  · apply D.portOf
    · rw [←projection_start]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hh,List.mem_cons_self⟩)
    exact fun _ hf => (mem_filter.mp hf).2
  apply D.portOf
  · rw [←projection_stop]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_,hh,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  exact fun _ hf => (mem_filter.mp hf).2

theorem ends (x : ℚ) : L.gate D.T D.R w x 0 ∈ D.boundary x ∧
    L.gate D.T D.R w x m ∈ D.boundary x := by
  have left : L.gate D.T D.R w x 0 = ⟨none,L.meter D.T D.R 0,∅,∅⟩ := by
    dsimp only [gate,fence,Fence.visible]
    simp [prior]
  have right : L.gate D.T D.R w x m = ⟨L.prior D.T D.R m,none,∅,∅⟩ := by
    have hm : L.meter D.T D.R m = none := by
      rw [meter,ite_eq_right]
      rintro ⟨i,hi⟩
      exact (D.T.ends i).not_ge (mem_filter.mp hi).2.2
    have hf (i : ι) : L.afterSlot D.T D.R i ≤ m :=
      (stop_spec (show D.T.last i+1 ≤ m from D.T.ends _)
        (Signal.correct (L.Qualifier D.T D.R i) _ _)).2.1
    dsimp only [gate,fence,Fence.visible]
    rw [hm]
    simp [fun i => (D.T.ends i).not_ge,fun i => (hf i).not_gt]
  have hp : L.prior D.T D.R m ∈ D.meters := by
    unfold prior
    split
    · exact List.mem_cons_self
    exact h.meter_list _
  rw [left,right]
  exact ⟨D.portOf (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,h.meter_list _,List.mem_cons_self⟩)) (by simp),D.portOf (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hp,List.mem_cons_of_mem _ List.mem_cons_self⟩)) (by simp)⟩

end Sample

end Scene
end SAP.Quantitative.Saturation
