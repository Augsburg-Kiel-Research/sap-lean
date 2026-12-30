/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePaint

@[expose] public section

/-! # Applying the coloring family to dyadic blocks -/
namespace SAP.Runtime
open Joint.Color Turing.MultiTapeTM


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (D x).Label} {i : ∀ x, (D x).Label} {r : Ω → ℕ}

theorem HasJob.block (h : HasJob e D i) (hr : Runs e r) :
    Runs e (fun x => block (r x) ((D x).X.height (i x))) :=
  (h.height.level.addZ hr.intCast).divZ (.const 8) (fun _ => by decide)

theorem HasJobs.index (h : HasJobs e D l) (hr : Runs e r) (hi : HasJob e D i) :
    Runs e (fun x => Joint.Color.index (D x).X (l x) (r x) (i x)) := by
  have blocks := Scan.map h (fun x j => block (r x) ((D x).X.height j))
    (HasJobs.item.block hr.capture)
  exact Scan.idxOf blocks.records (fun _ => Function.injective_id)
    (i := fun x => block (r x) ((D x).X.height (i x))) (hi.block hr)

theorem HasJobs.color (h : HasJobs e D l) (hd : HasInput e D) (hr : Runs e r)
    {f : Ω → Paint} (hf : HasPaint e (fun x => (l x).length) f) :
    HasTab e D (fun x => f x ∘ Joint.Color.index (D x).X (l x) (r x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasJobs c (fun u => D u.w) (fun u => l u.w) := h.capture
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hp : HasPaint c (fun u => (l u.w).length) (fun u => f u.w) := hf.capture
  apply hd.tab
  apply hp.apply (hc.index hr.capture hi)
  intro u
  unfold Joint.Color.index
  exact List.idxOf_le_length.trans (List.length_map _).le

theorem HasJobs.colors (h : HasJobs e D l) (hd : HasInput e D) :
    Scan e (fun x => colors (D x).X (l x)) (fun x => (D x).tab (A := Bool)) := by
  let c := read (fun _ : Ω => List.range 8) e (fun _ i => i)
  let d := read (fun u => family (l u.w).length) c (fun u => paint (l u.w).length)
  have hv : HasJobs d (fun u => D u.w.w) (fun u => l u.w.w) := h.capture.capture
  have hp : HasPaint d (fun u => (l u.w.w).length) (fun u => u.item) := Runs.item _ _ _
  have hr : Runs c (fun u => u.item) := Runs.slot
  apply Scan.bind (Runs.const (List.range 8)).records
  apply Scan.mapTo (Scan.count h).family.capture
  exact hv.color hd.capture.capture hr.capture hp

end SAP.Runtime
