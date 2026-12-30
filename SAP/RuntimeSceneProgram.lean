/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneLoop
public import SAP.RuntimeSceneLabels

@[expose] public section

/-! # The complete sweep dissection is a uniform polynomial-time algorithm -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


namespace HasScene

theorem rootTiles (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids)) :
    HasSweepSteps e D m (fun x => (J x).rootTiles) :=
  h.tiles (.const 0) (.const 0) h.bottom (h.rows hi)

theorem choices (h : HasScene e D J) :
    Scan e (fun x => (J x).choices) (fun x z => ((D x).region z.1,z.2)) := by
  let c := read (fun x => (J x).regions 0) e (fun x => (D x).region)
  have hr : HasArea c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hx := Runs.embEq (fun _ => meterKey) hr.P.previous
    (w := fun _ => none) (.const (meterKey none))
  have hy := Runs.embEq (fun _ => meterKey) hr.B.following
    (w := fun _ => none) (.const (meterKey none))
  have hz := (h.regions (.const 0)).filter (fun x r => decide (r.l = 0 ∧ r.v = m x ∧
    r.P.previous = none ∧ r.B.following = none)) ((hr.l.equal (.const 0)).conj
    ((hr.v.equal h.times.capture).conj (hx.conj hy)))
  exact hz.product (Runs.const [false,true]).records

theorem choicesOutput (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids))
    {r : ∀ x, Scene.Region (D x).Label} {z : Ω → Bool}
    (hr : HasArea e D r) (hz : Runs e z)
    (ht : HasSweepSteps e D m (fun x => (J x).rootTiles)) :
    HasMaybe e (fun x => (D x).answer) (fun x =>
      (Scene.zeroRow (J x) (J x).bottom (r x).src ((r x).dst (z x))
        (J x).rootTiles).map (Scene.result (J x))) := by
  apply HasMaybe.map (h.task hi h.bottom hr hz ht).zero
  exact h.capture.result (Runs.item _ _ _)

theorem solutions (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids)) :
    HasAnswers e D (fun x => (J x).solutions) := by
  apply Scan.options h.choices
  exact h.capture.choicesOutput hi.capture (Runs.item _ _ _).fst
    (Runs.item _ _ _).snd (h.rootTiles hi).capture

theorem run (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids)) :
    HasAnswer e D (fun x => (J x).run) :=
  (h.solutions hi).best h.data

end HasScene
end SAP.Runtime
