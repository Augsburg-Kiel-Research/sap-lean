/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepBlend

@[expose] public section

/-! Rows are stored at the current resolution. Replaying a child at the parent resolution preserves every check. -/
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

namespace Sample
variable (h : Sample T R M L w)
include h


theorem inflate (hh : L.High T R l u (level a g)) (hx : x ≤ cutoff a g)
    (hq : Panel T R M q l u (L.gate T R w (cutoff a g) l)
      (L.gate T R w (cutoff a g) (u+1)) (cutoff a g) (level a g)) :
    let q' := fun t => (q t).restore (L.sideLoad T R w x (cutoff a g) l u)
    Panel T R M q' l u (L.gate T R w x l) (L.gate T R w x (u+1)) x (level a g) ∧
    ∀ t, l ≤ t → t ≤ u → (q' t).visible X (cutoff a g) = q t := by
  intro q'
  have hm := hh.mute hq.range.2 h.physical h.witnesses
  have ha (t) (hl : l ≤ t) (hu : t ≤ u) := h.overlay hh hx hq hl hu
  have hs (t) (hl : l ≤ t) (hu : t ≤ u) :
      (q' t).src T = (L.gate T R w x t).blend X (cutoff a g) ((q t).src T) := by
    rw [← projection_start]
    exact restore_start (ha _ hl hu).date fun _ => hm.carries h.witnesses hl hu
  have he (t) (hl : l ≤ t) (hu : t ≤ u) :
      (q' t).dst T = (L.gate T R w x (t+1)).blend X (cutoff a g) ((q t).dst T) := by
    rw [← projection_stop]
    exact restore_stop (ha _ hl hu).date fun _ => hm.carries h.witnesses hl hu
  refine ⟨⟨⟨hq.dated,fun _ hl hu => (ha _ hl hu).valid,?_⟩,hq.range,?_,?_,hq.high,?_⟩,
    fun _ hl hu => (ha _ hl hu).project⟩
  · intro t hl hu
    rw [he _ hl hu.le,hs _ (by omega) hu,hq.link _ hl hu]
  · rw [hs _ le_rfl hq.range.1,hq.start,← gate_visible (t := l) hx,Fence.blend_visible]
  · rw [he _ hq.range.1 le_rfl,hq.stop,← gate_visible (t := u+1) hx,Fence.blend_visible]
  intro t hl hu f hf
  rcases mem_union.mp hf with hf|hf
  · exact hx.trans (hq.large _ hl hu _ hf)
  exact (mem_filter.mp ((ha _ hl hu).small _ hf).1).2

end Sample

end Scene
end SAP.Quantitative.Saturation
