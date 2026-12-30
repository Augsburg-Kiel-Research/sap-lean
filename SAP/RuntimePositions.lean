/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeContact

@[expose] public section

/-! # Computing all height grids for contact placements -/
namespace SAP.Runtime
open Contact

open Quantitative.Cutoff

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (D x).Label} {H S : Ω → List ℚ} {d : Ω → ℚ}

theorem Runs.anchors (h : Runs e H) (τ : ℚ) :
    Runs e (fun x => anchors τ (H x)) := by
  apply Runs.cons (.const 0)
  apply Runs.selectMany h
  apply Runs.select (.const (List.range (Contact.count τ)))
  exact Runs.slot.cast.mul (((Runs.const τ).mul Runs.slot.capture).div (.const 2))

theorem Runs.floors (h : Runs e S) (k : Runs e H) :
    Runs e (fun x => floors (S x) (H x)) := by
  apply Runs.cons (.const 0)
  apply Runs.keep
  · apply Runs.selectMany h
    apply Runs.select k.capture
    exact Runs.slot.capture.add Runs.slot
  · exact (Runs.const 0).le Runs.slot

theorem HasJobs.heights (h : HasJobs e D l) :
    Runs e (fun x => (l x).map (D x).X.height) :=
  Scan.map h _ HasJobs.item.height

theorem HasJobs.eligible (h : HasJobs e D l) (k : Runs e d) :
    Runs e (fun x => Slit.eligible (D x).X (d x) (l x)) := by
  have ht := Scan.filter h (fun x i => decide (d x ≤ (D x).X.height i))
    (k.capture.le HasJobs.item.height)
  exact HasJobs.heights ht

theorem HasJobs.outer (h : HasJobs e D l) (g : Limits) :
    Runs e (fun x => outer (D x).X (l x) g) :=
  (h.heights.anchors σ).grid h.heights g.depth

theorem HasJobs.places (h : HasJobs e D l) (hd : HasInput e D) (k : ℕ) (g : Limits) :
    HasPoints e (fun x => (D x).contact) (fun x => places (D x).X k (l x) g) := by
  have hlim : Runs e (fun x => limitHeight (D x).X k) :=
    (Runs.const (Quantitative.Cutoff.D k)).mul hd.capacity
  apply h.candidates hd (h.outer g)
  apply (((h.outer g).floors h.heights).grid (h.eligible hlim)
    (Slit.count 1 (Quantitative.Cutoff.D k))).congr
  intro x
  rw [← (counts (D x).X k).1]
  rfl

end SAP.Runtime
