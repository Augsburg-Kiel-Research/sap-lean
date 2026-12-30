/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTiny

@[expose] public section

/-! The wide and thin alternatives for a single free interval. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}

abbrev subInput (D : Source) (p : Uniform.Slot D.X.capacity) : Source :=
  {D with X := Uniform.sub D.X p}

theorem Timing.large (h : Timing e D T) (hs : Jobs e D s)
    (hp : Runs e (fun x => (p x).w)) (hl : Runs e (fun x => (p x).lo)) :
    HasAnswer e D (fun x => Uniform.large (T x) (p x) (s x)) := by
  let d := fun x => subInput (D x) (p x)
  let l := fun x => (T x).ids.filter fun i => decide (i ∈ s x)
  let c := read (fun x => (T x).ids) e (fun x => (D x).job)
  have ht : Jobs c (fun u => D u.w) (fun u => s u.w) := hs.capture
  have hh : HasJobs e D l := Scan.filter h.ids _ (ht.has HasJobs.item)
  have hg : HasInput e d := hp.pair h.data.snd
  let a := fun x => Explicit.large (d x).X Uniform.bound (l x)
  have ha : HasAnswer e D a := HasInput.large (D := d) hg (l := l) hh (fun x => (T x).nodup.filter _) Uniform.bound
  let r := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hb : HasAnswer r (fun u => D u.w) (fun u => a u.w) := ha.capture
  refine answer h.data (tasks ha h.data) (h.data.tab _ ?_)
  exact hl.capture.add (hb.addr HasJobs.item)

theorem Timing.uniform (h : Timing e D T) (hs : Jobs e D s)
    (hp : Runs e (fun x => (p x).w)) (hl : Runs e (fun x => (p x).lo)) :
    HasAnswer e D (fun x => Uniform.solve (T x) (p x) (s x)) :=
  (h.large hs hp hl).better (h.tiny hs hp hl) h.data

end Low

end SAP.Runtime
