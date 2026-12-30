/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.UnifiedScores
public import SAP.CellsSweepSide
public import SAP.QuantitativeOwnerComplete

@[expose] public section

/-! The complete trial list at one cutoff, followed by maximization over
all cutoffs. The width is an absolute constant fixed in the dissection proof. -/
namespace SAP.Quantitative.Cutoff
open Saturation
noncomputable section

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (tag : ι ↪ Fin (Fintype.card ι)) (W : ℕ)

def candidates (k : ℕ) :=
  comparisons X k ids hn all tag W (Contact.depth n) ++
    sweepOutputs X k ids hn all ++ ownerOutputs X k ids hn all

theorem candidates_valid (k : ℕ) (a : Answer ι)
    (ha : a ∈ candidates X ids hn all tag W k) : X.Valid a := by
  simp only [candidates,List.mem_append] at ha
  rcases ha with (hc|hs)|ho
  · exact comparisons_valid X k ids hn all tag W _ a hc
  · exact sweep_valid ids hn all a hs
  · exact ownerOutputs_valid X k ids hn all a ho

def algorithm := choose X (candidates X ids hn all tag W)

end
end SAP.Quantitative.Cutoff
