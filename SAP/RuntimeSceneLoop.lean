/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneSpace
public import SAP.RuntimeSceneTable

@[expose] public section

/-! # A guarded loop of polynomially many table computations -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


def sweepStage (D : Source) {m : ℕ} (J : Scene.Job D.X m) (k : ℕ) :=
  J.loop (J.top - (k:ℤ)) k

def sweepTable (D : Source) {m : ℕ} (J : Scene.Job D.X m) (k : ℕ) :=
  (sweepStage D J k).map (D.saved m)

theorem sweepNext (D : Source) {m : ℕ} (J : Scene.Job D.X m) (k : ℕ) :
    sweepStage D J (k+1) =
      Scene.tabulate J (J.top - ((k+1:ℕ):ℤ)) (sweepStage D J k) := by
  rw [sweepStage,Scene.Job.loop,sweepStage]
  rw [show J.top - ((k+1:ℕ):ℤ)+1 = J.top - (k:ℤ) by omega]

theorem HasScene.rows (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids)) :
    HasSweepRows e D m (fun x => (J x).rows) := by
  let n := fun x => (J x).depth
  let state := fun x => sweepTable (D x) (J x)
  let c := iterInput e n state
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) :=
    h.base Lap.w (Runs.input _).fst.fst
  have hj : HasJobs c (fun u => D u.w) (fun u => (J u.w).T.ids) := Runs.outer hi
  have hs : HasSweepRows c (fun u => D u.w) (fun u => m u.w)
      (fun u => sweepStage (D u.w) (J u.w) u.i) := Runs.prev
  have ht : Runs c (fun u => state u.w (u.i+1)) := by
    have hg := hc.top.subZ (Runs.num.plus (.const 1)).intCast
    apply (hc.tabulate hj hg hs).congr
    intro u
    dsimp only [state,sweepTable]
    rw [sweepNext]
  obtain ⟨b,hb,hb'⟩ := h.commonBudget hi
  obtain ⟨c',d',hsize⟩ := sumSize
  have hcost := h.data.tableSpace h.times hb h.depth c' d'
  have initial : Runs e (fun x => state x 0) := .const []
  apply (h.depth.iter state initial ht hcost.bound ?_).congr
  · intro x
    dsimp only [state,sweepTable,sweepStage,Scene.Job.rows]
    rw [show (J x).top - ((J x).depth:ℤ) = (J x).bottom+1 by have := (J x).span; omega]
  intro x i hle
  exact (Source.stored_loop (hb' x _ le_rfl) hle).bits_le hle hsize

end SAP.Runtime
