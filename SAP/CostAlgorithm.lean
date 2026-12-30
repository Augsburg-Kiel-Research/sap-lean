/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeThird
public import SAP.RuntimeOuter
public import SAP.RuntimeJointProgram
public import SAP.CostPriceTime
public import SAP.CellsTimeTests
public import SAP.CellsTimeMixed
public import SAP.CostSweep
public import SAP.CostLow
public import SAP.Algorithm

@[expose] public section

/-! Composition of the comparison algorithms and maximization over all cutoffs.
Each width parameter and the number of cutoffs are absolute constants. -/
namespace SAP.Runtime
open Quantitative Quantitative.Cutoff
open scoped Low

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

theorem HasInput.three (h : HasInput e D) (k : ℕ) (g : Limits) :
    HasAnswers e D (fun x => Cutoff.three (D x).X (D x).ids (D x).nodup
      (D x).all g (D x).tag k) := by
  apply Scan.append
  · exact Scan.append (h.firstOutputs k) (h.secondOutputs k)
  exact (h.ids.third h k g).single

theorem HasInput.foundations (h : HasInput e D) (k W m : ℕ) :
    HasAnswers e D (fun x => Cutoff.foundations (D x).X k (D x).ids
      (D x).nodup (D x).all (D x).tag W m) :=
  Scan.append (Scan.append (h.three k (outerLimits W m)) (h.tests k)) (h.mixedOutputs k)

theorem HasInput.comparisons (h : HasInput e D) (k W m : ℕ) :
    HasAnswers e D (fun x => Cutoff.comparisons (D x).X k (D x).ids
      (D x).nodup (D x).all (D x).tag W m) := by
  have hc := Scan.append (h.foundations k W m) (h.lowOutputs k)
  have hp := Scan.append (Scan.append hc (h.ids.outerOutputs h k W m)) (h.ids.jointOutputs h k W m)
  exact Scan.append (Scan.append hp (h.priceOutputs k Price.Plan.narrow))
    (h.priceOutputs k Price.Plan.wide)

theorem HasInput.candidates (h : HasInput e D) (W k : ℕ) :
    HasAnswers e D (fun x => Cutoff.candidates (D x).X (D x).ids
      (D x).nodup (D x).all (D x).tag W k) :=
  Scan.append (Scan.append (h.comparisons k W (Contact.depth n))
    (h.sweepOutputs k)) (h.ownerOutputs k)

theorem HasInput.algorithm (h : HasInput e D) (W : ℕ) :
    HasAnswer e D (fun x => Cutoff.algorithm (D x).X (D x).ids
      (D x).nodup (D x).all (D x).tag W) := by
  let L := fun x => Cutoff.candidates (D x).X (D x).ids (D x).nodup (D x).all (D x).tag W
  have hs : HasAnswers e D (fun x => (List.range trials).flatMap (L x)) := by
    apply (Runs.flatMapConst (List.range trials)
      (f := fun x k => (L x k).map (D x).answer)
      (fun k _ => h.candidates W k)).congr
    intro x
    rw [List.map_flatMap]
  exact hs.best h

end SAP.Runtime
