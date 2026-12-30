/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepOverlay

@[expose] public section

/-! The omitted records can be restored without changing new payments, consistency of the placement or the pruned frame. -/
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


set_option exponentiation.threshold 2048

namespace Overlay
variable (h : Overlay T R M a g p e J)
include h

theorem crossing (hf : f ∈ J) : f.Valid T R M (e.restore J) := by
  obtain ⟨hf',hs⟩ := h.small _ hf
  have ha := h.old.floor _ hf'
  obtain ⟨he,hw⟩ := h.silent _ hf
  have hl : f.tag.label.u ≤ e.slack := by
    have hu := ha.thin
    have hh : 0 < level a g := positive _
    unfold cutoff at hs
    linarith only [hu,h.high,hs,hh]
  refine ⟨ha.shape,ha.born,ha.dies,ha.located,ha.place,ha.walls,
    ⟨ha.value.1,hl⟩,ha.thin,fun ht => False.elim (hw ht.symm),?_,?_,?_,?_,?_,?_,
    fun _ => h.silent_at hf⟩
  · intro ht
    change f.tag.birth = e.t at ht
    dsimp only [Frame.restore]
    simp only [h.start _ hf ht,h.date]
    exact ha.started (ht.trans h.date)
  · intro ht
    change f.tag.death = e.t+1 at ht
    dsimp only [Frame.restore]
    simp only [h.stop _ hf ht,h.date]
    exact ha.stopped (by rw [← h.date]; exact ht)
  · dsimp only [Frame.restore]
    rw [h.date]
    exact ha.active
  · dsimp only [Frame.restore]
    simp only [Signal.Joins,Signal.slide,h.silent_at hf,ite_false,he,true_and]
  · intro ht
    exact ha.head (h.date.symm.trans ht)
  intro ht
  exact ha.tail (h.date.symm.trans ht)

theorem valid : (e.restore J).Valid T R M := by
  refine ⟨h.fresh.time,h.fresh.limit,h.fresh.single,h.fresh.gap,?_,?_,?_,?_⟩
  · intro d hd
    have ha := h.fresh.tall _ hd
    refine ⟨ha.shape,ha.here,ha.located,ha.place,ha.clear,ha.wide,ha.value,ha.attained,
      ha.reading,ha.reason.imp_right ?_⟩
    rintro ⟨f,hf,hh⟩
    exact ⟨f,mem_union_left _ hf,hh⟩
  · intro f hf
    rcases mem_union.mp hf with hf|hf
    · have ha := h.fresh.floor _ hf
      exact ⟨ha.shape,ha.born,ha.dies,ha.located,ha.place,ha.walls,ha.value,
        ha.thin,ha.attained,ha.started,ha.stopped,ha.active,ha.update,ha.head,ha.tail,ha.outside⟩
    exact h.crossing hf
  · intro d hd f hf
    rcases mem_union.mp hf with hf|hf
    · have ha := h.fresh.fits _ hd _ hf
      exact ⟨ha.different,ha.split,ha.slack⟩
    have ha := h.fits hd hf
    exact ⟨ha.different,ha.split,ha.slack⟩
  intro f hf z hz
  change e.Stacked T M f z
  rcases mem_union.mp hf with hf|hf <;> rcases mem_union.mp hz with hz|hz
  · exact h.fresh.stacked _ hf _ hz
  · exact (h.stacked hf hz).2
  · exact (h.stacked hz hf).1
  unfold Frame.Stacked
  rw [h.date]
  exact h.old.stacked _ (h.small _ hf).1 _ (h.small _ hz).1

theorem project : (e.restore J).visible X (cutoff a g) = e := by
  have hh : ((e.floor ∪ J).filter fun z => cutoff a g ≤ X.height z.tag.id) = e.floor := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hu⟩ := mem_filter.mp hz
      exact (mem_union.mp hz).resolve_right (fun he => (h.small _ he).2.not_ge hu)
    intro hz
    exact mem_filter.mpr ⟨mem_union_left _ hz,h.large _ hz⟩
  dsimp only [Frame.restore,Frame.visible]
  rw [hh]

end Overlay

end Scene
end SAP.Quantitative.Saturation
