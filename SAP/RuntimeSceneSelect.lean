/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneClock
public import SAP.RuntimeSceneBundle
public import SAP.CostRun
public import SAP.CostReverse

@[expose] public section

/-! # Solving one table row and reading its stored choices -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {P : Ω → SweepTask}
    {a : ∀ x, (P x).C.Arc} {i : ∀ x, (P x).C.Index} {j : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).C.State}


def SweepTask.selection (P : SweepTask) (y : Scene.Book.Pick P.C) :=
  (y.choices.map Fin.val,P.D.answer y.placed)

namespace HasTask

theorem fixedSelect (h : HasTask e P) (K : ℕ) (hk : ∀ x, (P x).C.count = K) :
    HasMaybe e (fun x => (P x).selection)
      (fun x => (P x).C.select (P x).J.T (P x).J.hc) := by
  classical
  have hb := h.board K hk
  have hu := h.chains.run hb h.times
    (fun x => Palette.geometry (P x).J.T (P x).J.R (P x).J.a (P x).g (P x).J.hc.le)
    accuracy (by norm_num [accuracy]) (by norm_num [accuracy])
  refine HasMaybe.map hu (fun x => (P x).C.project) (fun x => (P x).selection) ?_
  exact (Runs.item _ _ _).snd.pair (Runs.item _ _ _).fst.snd.snd

theorem select (h : HasTask e P) :
    HasMaybe e (fun x => (P x).selection)
      (fun x => (P x).C.select (P x).J.T (P x).J.hc) := by
  apply h.cells.count.byCount _ (fun x => Palette.size _ _ _)
  intro k
  let f := fun u : {x // (P x).C.count = k} => u.val
  exact (h.base f (Runs.input _)).fixedSelect k (fun u => u.property)

theorem choices (h : HasTask e P) {y : ∀ x, Scene.Book.Pick (P x).C}
    (hy : Runs e (fun x => (P x).selection (y x))) :
    HasParcel e (fun x => (P x).D) (fun x => (P x).m)
      (fun x => bundle ((P x).C.steps (y x).choices)) := by
  have hs : Scan e (fun x => (y x).choices) (fun _ i => i.val) := hy.fst
  let c := read (fun x => (y x).choices) e (fun _ i => i.val)
  have hc : HasTask c (fun u => P u.w) := h.capture
  have ht := hc.get (i := fun u : Cursor (fun x => (y x).choices) => u.item) (Runs.item _ _ _)
  have hu := hs.mapTo (fun x => (P x).tiles.get) (fun x => (P x).D.tile (P x).m) ht
  exact HasSweepSteps.bundleRun hu h.scene.data h.scene.times

theorem choose (h : HasTask e P) :
    HasMaybe e (fun x => (P x).D.parcel (P x).m)
      (fun x => Scene.chooseRow (P x).J (P x).g (P x).start (P x).goal (P x).tiles) := by
  let l := fun x => ((P x).C.select (P x).J.T (P x).J.hc).toList
  let c := read l e (fun x => (P x).selection)
  have hc : HasTask c (fun u => P u.w) := h.capture
  have hy : Runs c (fun u => (P u.w).selection u.item) := Runs.item _ _ _
  have hf := hc.choices (y := fun u : Cursor l => u.item) hy
  apply HasMaybe.map h.select
  have hz : HasAnswer c (fun u => (P u.w).D) (fun u => u.item.placed) := hy.snd
  exact hf.add hz hc.scene.data

theorem zero (h : HasTask e P) :
    HasMaybe e (fun x => (P x).D.parcel (P x).m)
      (fun x => Scene.zeroRow (P x).J (P x).g (P x).start (P x).goal (P x).tiles) := by
  let l := fun x => ((P x).C.select (P x).J.T (P x).J.hc).toList
  let c := read l e (fun x => (P x).selection)
  have hc : HasTask c (fun u => P u.w) := h.capture
  apply HasMaybe.map h.select
  exact hc.choices (y := fun u : Cursor l => u.item) (Runs.item _ _ _)

end HasTask
end SAP.Runtime
