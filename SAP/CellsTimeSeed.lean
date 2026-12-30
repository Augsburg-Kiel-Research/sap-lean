/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeSchedule
public import SAP.CellsTimeGap

@[expose] public section

/-! Evaluating a single seed entry includes all profit guesses, crop, translation and verification. -/
namespace SAP.Runtime
open Cells


open Tiny.Layer
variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {U : ∀ x, Finset (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}

open Quantitative.Cutoff Slit

theorem HasSubset.gap (h : HasSubset e D U) (hd : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Gap.outputs (trial k (D x).X.cap_pos).1
      (D x).ids (D x).nodup (D x).all (U x)) := by
  let slots := fun x => (D x).gap k (U x)
  let hp := fun x => Gap.bounds (trial k (D x).X.cap_pos).1
      (D x).ids (D x).nodup (D x).all (U x)
  have hlo : 0 < η := by norm_num [η,Quantitative.Cutoff.e,n]
  have hhi : η ≤ 1/32 := by norm_num [η,Quantitative.Cutoff.e,n]
  let attempts := fun x => (slots x).B.outputs (hp x) η hlo hhi
  have hh : HasAnswers e D attempts :=
    (h.gapSlots hd k).outputs (columns 1 (Quantitative.Cutoff.D k) (slit k) (band k))
      (fun x => (counts (D x).X k).2) hp η hlo hhi
  let s := Runtime.read attempts e (fun x => (D x).answer)
  have hb : HasAnswer s (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasSubset s (fun u => D u.w) (fun u => U u.w) := h.capture
  apply Scan.mapTo hh
  exact hs.restore hd.capture (hd.firstSide k).capture hb

theorem HasSchedule.seed (h : HasSchedule e D T) (k : ℕ) (hl : Runs e l) (hu : Runs e u) :
    HasAnswer e D (fun x => Quantitative.Cutoff.seed (D x).X k (D x).ids (D x).nodup
      (D x).all (T x) (l x) (u x)) :=
  ((h.subset hl hu).gap h.data k).best h.data

end SAP.Runtime
