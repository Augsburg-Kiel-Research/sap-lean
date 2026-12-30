/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneSelect
public import SAP.CellsSweepTabulate

@[expose] public section

/-! # Computing one whole table from the table at the preceding rank -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {E : ∀ x, List (Scene.Step (D x).Label (m x))}
    {b : ∀ x, Scene.Step (D x).Label (m x)}
    {t : ∀ x, Scene.Record (D x).Label}
    {rs : ∀ x, List (Scene.Record (D x).Label)}
    {r : ∀ x, Scene.Region (D x).Label}
    {f : ∀ x, Scene.Frame (D x).Label}
    {F : ∀ x, Scene.Parcel (D x).Label}
    {g : Ω → ℤ} {v w : Ω → ℚ} {flag : Ω → Bool}


def sweepTask (D : Source) {m : ℕ} (J : Scene.Job D.X m) (g : ℤ)
    (r : Scene.Region D.Label) (flag : Bool) (E : List (Scene.Step D.Label m)) : SweepTask :=
  ⟨D,m,J,g,r.src,r.dst flag,E⟩

theorem HasScene.task (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids))
    (hg : Runs e g) (hr : HasArea e D r) (hf : Runs e flag) (ht : HasSweepSteps e D m E) :
    HasTask e (fun x => sweepTask (D x) (J x) (g x) (r x) (flag x) (E x)) :=
  ⟨h,hi,hg,hr.P.pair (hr.l.pair (.const false)),hr.B.pair (hr.v.pair hf),ht⟩

theorem HasScene.storeRow (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids))
    (hg : Runs e g) (hr : HasArea e D r) (hf : Runs e flag) (ht : HasSweepSteps e D m E) :
    HasMaybe e (fun x => (D x).saved (m x))
      (fun x => Scene.storeRow (J x) (g x) (E x) (r x) (flag x)) := by
  apply HasMaybe.map (h.task hi hg hr hf ht).choose
  exact hr.capture.pair (hf.capture.pair (Runs.item _ _ _))

theorem HasScene.tabulate (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids))
    (hg : Runs e g) (hs : HasSweepRows e D m rs) :
    HasSweepRows e D m (fun x => Scene.tabulate (J x) (g x) (rs x)) := by
  have hx := h.shift.cutoff hg
  have hy := h.shift.sceneLevel hg
  have ht := h.tiles hx hy hg hs
  have ht' := (h.regions hx).product (Runs.const [false,true]).records
  apply Scan.options ht'
  exact h.capture.storeRow hi.capture hg.capture
    (Runs.item _ _ _).fst (Runs.item _ _ _).snd ht.capture

end SAP.Runtime
