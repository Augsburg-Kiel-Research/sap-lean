/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimBits
public import SAP.CostResidue

@[expose] public section

/-! # Both alternating lists of dyadic levels -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

open Trim.Matrix
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R}
    {V : Ω → Finset ℚ} {roof : Ω → ℚ}

theorem Runs.descend {u : Ω → List ℤ} (h : Runs e u) :
    Runs e (fun x => (u x).toFinset.sort (· ≥ ·)) := by
  apply (Scan.sort h.dedup.records (fun _ z => -(z:ℚ)) Runs.slot.ratZ.neg).congr
  intro x
  refine (List.map_id _).trans ?_
  simp only [neg_le_neg_iff,Int.cast_le]
  let l := (u x).dedup.mergeSort (fun i j => decide (i ≥ j))
  have he : l.toFinset = (u x).toFinset := by ext; simp [l]
  have hd : l.Nodup := List.nodup_mergeSort.mpr (List.nodup_dedup _)
  rw [← he]
  exact ((List.toFinset_sort (· ≥ ·) hd).mpr (List.pairwise_mergeSort' _ _)).symm

theorem Runs.parity (hv : Low.Rationals e V) (hr : Runs e roof) (d : Bool) :
    Runs e (fun x => Trim.Matrix.parity (V x) (roof x) d) := by
  have ha := hv.sorted.select (fun _ z => Tiny.level z) Runs.slot.level
  have hb := ha.keep (fun x n => decide (Tiny.pow2 n ≤ roof x)) (Runs.slot.pow2.le hr.capture)
  have hc := hb.keep (fun _ n => decide (decide (n%2 = 0) = d))
    (((Runs.slot.modZ (.const 2)).equal (.const 0)).equal (.const d))
  apply hc.descend.congr
  intro x
  unfold Trim.Matrix.parity
  apply congrArg (fun s : Finset ℤ => s.sort (· ≥ ·))
  ext
  simp [levels,and_assoc,and_comm]

end SAP.Runtime
