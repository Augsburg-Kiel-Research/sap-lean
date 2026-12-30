/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneFrames

@[expose] public section

/-! # Record access to sweep frames, witnesses, actors and port endpoints -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}

abbrev HasTall (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.TallTag (D x).Label) :=
  Runs e (fun x => (D x).mark (t x))

abbrev HasBody (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.FloorTag (D x).Label) :=
  Runs e (fun x => (D x).body (t x))

abbrev HasActor (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.Crossing (D x).Label) :=
  Runs e (fun x => (D x).actor (t x))

abbrev HasLive (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.Ongoing (D x).Label) :=
  Runs e (fun x => (D x).live (t x))

abbrev HasView (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.Frame (D x).Label) :=
  Runs e (fun x => (D x).view (t x))

abbrev HasFence (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.Fence (D x).Label) :=
  Runs e (fun x => (D x).fence (t x))

abbrev HasPort (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.Vertex (D x).Label) :=
  Runs e (fun x => (D x).vertex (t x))

abbrev HasArea (e : Ω → R) (D : Ω → Source) (t : ∀ x, Scene.Region (D x).Label) :=
  Runs e (fun x => (D x).region (t x))

theorem HasTall.item {s : ∀ x, Finset (Scene.TallTag (D x).Label)} :
    HasTall (setRead s e (fun x => (D x).mark)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasBody.item {s : ∀ x, Finset (Scene.FloorTag (D x).Label)} :
    HasBody (setRead s e (fun x => (D x).body)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasActor.item {s : ∀ x, Finset (Scene.Crossing (D x).Label)} :
    HasActor (setRead s e (fun x => (D x).actor)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasLive.item {s : ∀ x, Finset (Scene.Ongoing (D x).Label)} :
    HasLive (setRead s e (fun x => (D x).live)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasView.item {s : ∀ x, Finset (Scene.Frame (D x).Label)} :
    HasView (setRead s e (fun x => (D x).view)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasFence.item {s : ∀ x, Finset (Scene.Fence (D x).Label)} :
    HasFence (setRead s e (fun x => (D x).fence)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasPort.item {s : ∀ x, Finset (Scene.Vertex (D x).Label)} :
    HasPort (setRead s e (fun x => (D x).vertex)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasArea.item {s : ∀ x, Finset (Scene.Region (D x).Label)} :
    HasArea (setRead s e (fun x => (D x).region)) (fun u => D u.w) (fun u => u.item) :=
  HasSet.item

theorem HasTall.id {f : ∀ x, Scene.TallTag (D x).Label} (h : HasTall e D f) :
    HasJob e D (fun x => (f x).id) := h.fst

theorem HasTall.witness {f : ∀ x, Scene.TallTag (D x).Label} (h : HasTall e D f) :
    Runs e (fun x => (f x).witness) := h.snd.snd

theorem HasBody.id {f : ∀ x, Scene.FloorTag (D x).Label} (h : HasBody e D f) :
    HasJob e D (fun x => (f x).id) := h.fst

theorem HasBody.label {f : ∀ x, Scene.FloorTag (D x).Label} (h : HasBody e D f) :
    Runs e (fun x => floorKey (f x).label) := h.snd.fst

theorem HasBody.witness {f : ∀ x, Scene.FloorTag (D x).Label} (h : HasBody e D f) :
    Runs e (fun x => (f x).witness) := h.snd.snd.fst

theorem HasBody.birth {f : ∀ x, Scene.FloorTag (D x).Label} (h : HasBody e D f) :
    Runs e (fun x => (f x).birth) := h.snd.snd.snd.fst

theorem HasBody.death {f : ∀ x, Scene.FloorTag (D x).Label} (h : HasBody e D f) :
    Runs e (fun x => (f x).death) := h.snd.snd.snd.snd.fst

theorem HasBody.head {f : ∀ x, Scene.FloorTag (D x).Label} (h : HasBody e D f) :
    Runs e (fun x => replyKey ((f x).head)) := h.snd.snd.snd.snd.snd.fst

theorem HasBody.tail {f : ∀ x, Scene.FloorTag (D x).Label} (h : HasBody e D f) :
    Runs e (fun x => replyKey ((f x).tail)) := h.snd.snd.snd.snd.snd.snd

theorem HasActor.tag {f : ∀ x, Scene.Crossing (D x).Label} (h : HasActor e D f) :
    HasBody e D (fun x => (f x).tag) := h.fst

theorem HasActor.before {f : ∀ x, Scene.Crossing (D x).Label} (h : HasActor e D f) :
    Runs e (fun x => replyKey ((f x).before)) := h.snd.fst

theorem HasActor.after {f : ∀ x, Scene.Crossing (D x).Label} (h : HasActor e D f) :
    Runs e (fun x => replyKey ((f x).after)) := h.snd.snd

theorem HasLive.tag {f : ∀ x, Scene.Ongoing (D x).Label} (h : HasLive e D f) :
    HasBody e D (fun x => (f x).tag) := h.fst

theorem HasLive.state {f : ∀ x, Scene.Ongoing (D x).Label} (h : HasLive e D f) :
    Runs e (fun x => replyKey ((f x).state)) := h.snd

theorem HasView.t {f : ∀ x, Scene.Frame (D x).Label} (h : HasView e D f) :
    Runs e (fun x => (f x).t) := h.fst

theorem HasView.previous {f : ∀ x, Scene.Frame (D x).Label} (h : HasView e D f) :
    Runs e (fun x => meterKey ((f x).previous)) := h.snd.fst

theorem HasView.reading {f : ∀ x, Scene.Frame (D x).Label} (h : HasView e D f) :
    Runs e (fun x => meterKey ((f x).reading)) := h.snd.snd.fst

theorem HasView.following {f : ∀ x, Scene.Frame (D x).Label} (h : HasView e D f) :
    Runs e (fun x => meterKey ((f x).following)) := h.snd.snd.snd.fst

theorem HasView.slack {f : ∀ x, Scene.Frame (D x).Label} (h : HasView e D f) :
    Runs e (fun x => (f x).slack) := h.snd.snd.snd.snd.fst

theorem HasView.tall {f : ∀ x, Scene.Frame (D x).Label} (h : HasView e D f) :
    HasSet e (fun x => (D x).mark) (fun x => (f x).tall) := h.snd.snd.snd.snd.snd.fst

theorem HasView.floor {f : ∀ x, Scene.Frame (D x).Label} (h : HasView e D f) :
    HasSet e (fun x => (D x).actor) (fun x => (f x).floor) := h.snd.snd.snd.snd.snd.snd

theorem HasFence.previous {f : ∀ x, Scene.Fence (D x).Label} (h : HasFence e D f) :
    Runs e (fun x => meterKey ((f x).previous)) := h.fst

theorem HasFence.following {f : ∀ x, Scene.Fence (D x).Label} (h : HasFence e D f) :
    Runs e (fun x => meterKey ((f x).following)) := h.snd.fst

theorem HasFence.tall {f : ∀ x, Scene.Fence (D x).Label} (h : HasFence e D f) :
    HasSet e (fun x => (D x).mark) (fun x => (f x).tall) := h.snd.snd.fst

theorem HasFence.floor {f : ∀ x, Scene.Fence (D x).Label} (h : HasFence e D f) :
    HasSet e (fun x => (D x).live) (fun x => (f x).floor) := h.snd.snd.snd

theorem HasTall.label {f : ∀ x, Scene.TallTag (D x).Label} (h : HasTall e D f) :
    Runs e (fun x => tallKey (f x).label) := h.snd.fst

theorem HasArea.l {f : ∀ x, Scene.Region (D x).Label} (h : HasArea e D f) :
    Runs e (fun x => (f x).l) := h.fst.fst

theorem HasArea.v {f : ∀ x, Scene.Region (D x).Label} (h : HasArea e D f) :
    Runs e (fun x => (f x).v) := h.fst.snd

theorem HasArea.P {f : ∀ x, Scene.Region (D x).Label} (h : HasArea e D f) :
    HasFence e D (fun x => (f x).P) := h.snd.fst

theorem HasArea.B {f : ∀ x, Scene.Region (D x).Label} (h : HasArea e D f) :
    HasFence e D (fun x => (f x).B) := h.snd.snd

end SAP.Runtime
