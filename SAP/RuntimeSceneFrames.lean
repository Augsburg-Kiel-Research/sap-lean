/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneMenu

@[expose] public section

/-! # The polynomial frame catalogue, including the endpoint replies -/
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

theorem identifiers (h : HasScene e D J) :
    HasJobs e D (fun x => Scene.Job.identifiers (ι := (D x).Label)) :=
  (Low.allJobs h.data).sorted

theorem marks (h : HasScene e D J) :
    Scan e (fun x => (J x).marks) (fun x => (D x).mark) := by
  let c := read (fun x => Scene.Job.identifiers (ι := (D x).Label)) e (fun x => (D x).job)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  apply Scan.bind h.identifiers
  apply ((hc.tallList hi).product hc.times.range.records).mapTo
  exact hi.capture.pair (Runs.item _ _ _)

theorem bodies (h : HasScene e D J) :
    Scan e (fun x => (J x).bodies) (fun x => (D x).body) := by
  let c := read (fun x => Scene.Job.identifiers (ι := (D x).Label)) e (fun x => (D x).job)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hs := hc.times.range.records
  have ht := (hc.times.plus (.const 1)).range.records
  have hr := hc.times.replies
  apply Scan.bind h.identifiers
  apply ((hc.floorList hi).product (hs.product (hs.product
    (ht.product (hr.product hr))))).mapTo
  exact hi.capture.pair (Runs.item _ _ _)

theorem actors (h : HasScene e D J) :
    Scan e (fun x => (J x).actors) (fun x => (D x).actor) := by
  apply (h.bodies.product (h.times.replies.product h.times.replies)).mapTo
  exact Runs.item _ _ _

theorem meters (h : HasScene e D J) :
    Scan e (fun x => (J x).meters) (fun _ => meterKey) := by
  let c := read (fun x => Scene.Job.identifiers (ι := (D x).Label)) e (fun x => (D x).job)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have l := Scan.flatMap h.identifiers (fun x i => ((J x).tallList i).map Tall.band)
    ((hc.tallList hi).map (fun _ => Tall.band) (Runs.item _ _ _).snd.fst)
  apply Scan.cons (i := fun _ => none) _ (Runs.const (meterKey none))
  apply (h.scalars.sorted.append l).records.mapTo
  exact Runs.slot.single

theorem frameList (h : HasScene e D J) (k : ℕ) :
    Scan e (fun x => (J x).frameList k) (fun x => (D x).view) := by
  have t := h.meters
  have u := h.scalars.sorted.records
  have v := (h.marks.bags 1).product (h.actors.bags k)
  apply (h.times.range.records.product (t.product (t.product (t.product (u.product v))))).mapTo
  exact Runs.item _ _ _

end HasScene
end SAP.Runtime
