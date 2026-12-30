/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepPanel

@[expose] public section

/-! Any optimal higher row with the prescribed cuts may replace the comparison row. Hidden records interact only with inherited labels. -/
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

variable {c y : ℚ} {p b' : Fence ι}


structure Sample (T : Schedule X m) (R : ℚ) (M : Menu ι) (L : Scene ι) (w : ι → ℕ) : Prop where
  hr : 0 ≤ R
  hc : 2*R < X.capacity
  listed : L.Listed M
  physical : L.Physical X R
  separate : L.query → L.Separate X
  witnesses : L.Witnesses T R w

namespace Sample
variable (h : Sample T R M L w)
include h

theorem valid (ht : t < m) (hs : level a g ≤ L.slack T R t) (hx : x ≤ cutoff a g) :
    (L.projection T R w x t).Valid T R M :=
  projection_valid h.physical h.hr h.listed (fun _ _ hp =>
    hx.trans (le_of_not_gt fun hh => hidden_pair h.physical hh hs hp.1 hp.2.2))
    h.separate ht h.witnesses

theorem panel (hl : l ≤ u) (hu : u < m) (hh : L.High T R l u (level a g)) (hx : x ≤ cutoff a g) :
    Panel T R M (L.projection T R w x) l u (L.gate T R w x l) (L.gate T R w x (u+1))
      x (level a g) := by
  refine ⟨⟨fun _ _ _ => rfl,fun _ hl' hu' => h.valid (hu'.trans_lt hu) (hh _ hl' hu') hx,
    fun _ _ _ => projection_stop.trans projection_start.symm⟩,⟨hl,hu⟩,projection_start,
    projection_stop,hh,?_⟩
  intro t _ _ f hf
  exact (mem_filter.mp hf).2

theorem overlay (hh : L.High T R l u (level a g)) (hx : x ≤ cutoff a g)
    (hq : Panel T R M q l u (L.gate T R w (cutoff a g) l)
      (L.gate T R w (cutoff a g) (u+1)) (cutoff a g) (level a g))
    (hl : l ≤ t) (hu : t ≤ u) :
    Overlay T R M a g (L.projection T R w x t) (q t) (L.sideLoad T R w x (cutoff a g) l u) := by
  have ht := hu.trans_lt hq.range.2
  have hm := hh.mute hq.range.2 h.physical h.witnesses
  have hc := fun f => (hm.carries (x := x) (f := f) h.witnesses hl hu).mp
  have he := hq.dated _ hl hu
  refine ⟨h.valid ht (hh _ hl hu) hx,hq.checked _ hl hu,he,hq.high _ hl hu,
    by rw [← h.listed.type]; exact h.physical.narrow.2,h.hc,hc,hq.large _ hl hu,?_,?_,?_,?_,?_⟩
  · intro f hf
    obtain ⟨hf',hs⟩ := hc _ hf
    obtain ⟨j,hj,hj',_,rfl⟩ := projection_floor.mp hf'
    obtain ⟨o,_,ho⟩ := mem_image.mp hf
    refine ⟨by rw [← ho]; rfl,?_⟩
    rw [he]
    change w j ≠ t
    rcases hm.paid _ hj hs with he|he <;> omega
  · intro f hf hb
    obtain ⟨hf',hs⟩ := hc _ hf
    obtain ⟨j,hj,hj',_,rfl⟩ := projection_floor.mp hf'
    have h' := hm.born hj hs (hj'.1.trans (by omega))
    change L.firstSlot T R j = (q t).t at hb
    have e : t = l := by omega
    subst t
    exact congrArg Fence.previous hq.start
  · intro f hf hd
    obtain ⟨hf',hs⟩ := hc _ hf
    obtain ⟨j,hj,hj',_,rfl⟩ := projection_floor.mp hf'
    have h' := hm.dies hj hs (hl.trans hj'.2.le)
    change L.afterSlot T R j = (q t).t+1 at hd
    have e : t = u := by omega
    subst t
    exact congrArg Fence.following hq.stop
  · intro d hd hv
    obtain ⟨A,hA,_,rfl⟩ := (inherited_tall hh h.witnesses hl hu).mp (hq.marks hl hu hd hv)
    exact projection_tall.mpr ⟨A,hA,rfl⟩
  intro z hz hv
  obtain ⟨j,hj,he,hc',_,e⟩ := (inherited_floor hh h.witnesses hl hu).mp (hq.bodies hl hu hz hv)
  exact ⟨_,projection_floor.mpr ⟨j,hj,he,hx.trans hc',rfl⟩,e⟩

end Sample

end Scene
end SAP.Quantitative.Saturation
