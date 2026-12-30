/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneAccess

@[expose] public section

/-! # Enumeration and projection of the two ports of a frame -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {f : ∀ x, Scene.Frame (D x).Label} {p : ∀ x, Scene.Fence (D x).Label}
    {v : Ω → ℚ}

theorem HasScene.src (h : HasScene e D J) (hf : HasView e D f) :
    HasFence e D (fun x => (f x).src (J x).T) := by
  let c := setRead (fun x => (f x).tall) e (fun x => (D x).mark)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have ht := hf.tall.filter (fun x a => (J x).T.first a.id < (f x).t)
    ((hc.first.apply HasTall.item.id).ltN hf.t.capture)
  have hu := hf.floor.filter (fun x a => a.tag.birth < (f x).t)
    (HasActor.item.tag.birth.ltN hf.t.capture)
  have hw := hu.image (b := fun x => (D x).live) (fun _ => Crossing.src)
    ((Runs.item _ _ _).fst.pair (Runs.item _ _ _).snd.fst)
  exact hf.previous.pair (hf.reading.pair (ht.pair hw))

theorem HasScene.dst (h : HasScene e D J) (hf : HasView e D f) :
    HasFence e D (fun x => (f x).dst (J x).T) := by
  let c := setRead (fun x => (f x).tall) e (fun x => (D x).mark)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have ht := hf.tall.filter (fun x a => (f x).t < (J x).T.last a.id)
    (hf.t.capture.ltN (hc.last.apply HasTall.item.id))
  have hu := hf.floor.filter (fun x a => (f x).t+1 < a.tag.death)
    ((hf.t.plus (.const 1)).capture.ltN HasActor.item.tag.death)
  have hw := hu.image (b := fun x => (D x).live) (fun _ => Crossing.dst)
    ((Runs.item _ _ _).fst.pair (Runs.item _ _ _).snd.snd)
  exact hf.reading.pair (hf.following.pair (ht.pair hw))

theorem HasFence.visible (hp : HasFence e D p) (hv : Runs e v) :
    HasFence e D (fun x => (p x).visible (D x).X (v x)) := by
  have hu := hp.floor.filter (fun x a => v x ≤ (D x).X.height a.tag.id)
    (hv.capture.le HasLive.item.tag.id.height)
  exact hp.previous.pair (hp.following.pair (hp.tall.pair hu))

theorem HasView.visible (hf : HasView e D f) (hv : Runs e v) :
    HasView e D (fun x => (f x).visible (D x).X (v x)) := by
  have hu := hf.floor.filter (fun x a => v x ≤ (D x).X.height a.tag.id)
    (hv.capture.le HasActor.item.tag.id.height)
  exact hf.t.pair (hf.previous.pair (hf.reading.pair
    (hf.following.pair (hf.slack.pair (hf.tall.pair hu)))))

theorem HasScene.ports (h : HasScene e D J) :
    Scan e (fun x => (J x).ports) (fun x => (D x).fence) := by
  apply Scan.append
  · let c := read (fun x => (J x).frameList maxActors) e (fun x => (D x).view)
    have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
    have hf : HasView c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
    apply (h.frameList maxActors).bind
    exact (hc.src hf).cons (hc.dst hf).single
  apply h.meters.bind
  let c := read (fun x => (J x).meters) e (fun _ => meterKey)
  have ho : Runs c (fun u => meterKey u.item) := Runs.item _ _ _
  have hn := Runs.const (e := c) (meterKey none)
  have hz := (HasSet.empty (e := c) (a := fun u => (D u.w).mark)).pair
    (HasSet.empty (e := c) (a := fun u => (D u.w).live))
  exact (hn.pair (ho.pair hz)).cons (ho.pair (hn.pair hz)).single

theorem HasScene.boundary (h : HasScene e D J) (hv : Runs e v) :
    Scan e (fun x => (J x).boundary (v x)) (fun x => (D x).fence) := by
  let c := read (fun x => (J x).ports) e (fun x => (D x).fence)
  have hf : HasFence c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  apply h.ports.mapTo
  exact hf.visible hv.capture

theorem HasScene.regions (h : HasScene e D J) (hv : Runs e v) :
    Scan e (fun x => (J x).regions (v x)) (fun x => (D x).region) := by
  have t := (h.times.plus (.const 1)).range
  have s := (t.product t).keep (fun _ z => decide (z.1 < z.2))
    (Runs.slot.fst.ltN Runs.slot.snd)
  have b := h.boundary hv
  apply (s.records.product (b.product b)).mapTo
  exact Runs.item _ _ _

end SAP.Runtime
