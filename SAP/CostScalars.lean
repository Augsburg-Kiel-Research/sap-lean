/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPrices
public import SAP.CellsSweepSolve
public import SAP.RuntimeSets

@[expose] public section

/-! The sweep requires ranks for pair slacks as well as single residuals. -/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

open Quantitative.Saturation Finset

theorem Runs.ratZ {a : Ω → ℤ} (h : Runs e a) :
    Runs e (fun x => (a x : ℚ)) := by
  apply (h.toNat.cast.sub h.minusPart.cast).congr
  intro x
  exact_mod_cast (show ((a x).toNat:ℤ) - (-a x).toNat = a x by omega)

theorem Runs.sortZ {u : Ω → List ℤ} (h : Runs e u) :
    Runs e (fun x => (u x).toFinset.sort (· ≤ ·)) := by
  apply (Scan.sort h.dedup.records (fun _ z => (z:ℚ)) Runs.slot.ratZ).congr
  intro x
  refine (List.map_id _).trans ?_
  simp only [Int.cast_le]
  let l := (u x).dedup.mergeSort (fun i j => decide (i ≤ j))
  have he : l.toFinset = (u x).toFinset := by ext; simp [l]
  have hd : l.Nodup := List.nodup_mergeSort.mpr (List.nodup_dedup _)
  rw [← he]
  exact ((List.toFinset_sort (· ≤ ·) hd).mpr (List.pairwise_mergeSort' _ _)).symm

variable {D : Ω → Source} {r : Ω → ℚ} {a : Ω → ℕ}

def slackList (D : Source) (v : ℚ) : List ℚ :=
  v :: (D.ids.map (Scene.r D.X) ++ D.ids.flatMap fun i =>
    D.ids.map fun j => Scene.r D.X i - D.X.height j)

theorem slackList_set (D : Source) (v : ℚ) :
    (slackList D v).toFinset = Scene.scalars D.X v := by
  ext
  simp [slackList,Scene.scalars,D.all]

theorem HasInput.slacks (h : HasInput e D) (hr : Runs e r) :
    Runs e (fun x => slackList (D x) (r x)) := by
  apply hr.cons
  apply Runs.append
  · apply Scan.map h.ids
    exact h.capacity.capture.sub (Runs.item _ _ _).fst.snd.snd.fst
  apply Scan.flatMap h.ids
  apply Scan.map (Runs.capture h.ids)
  exact (h.capacity.capture.sub (Runs.item _ _ _).fst.snd.snd.fst).capture.sub
    (Runs.item _ _ _).fst.snd.snd.fst

theorem HasInput.ranks (h : HasInput e D) (hr : Runs e r) (ha : Runs e a) :
    Runs e (fun x => Scene.indices (D x).X (r x) (a x)) := by
  have hh := (h.slacks hr).select (fun x => Palette.rank (a x)) (Runs.slot.rank ha.capture)
  apply hh.sortZ.congr
  intro x
  rw [List.toFinset_map,slackList_set]
  rfl

end SAP.Runtime
