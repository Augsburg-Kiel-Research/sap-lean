/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Unified
public import SAP.OwnerFloor
public import SAP.JointProgram
public import SAP.CellsMixed

@[expose] public section


namespace SAP.Quantitative.Cutoff
open Price

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (tag : ι ↪ Fin (Fintype.card ι)) (W m : ℕ)

def foundations :=
  three X ids hn all (outerLimits W m) tag k ++ tests X k ids hn all ++
    mixedOutputs X k ids hn all

def comparisons :=
  foundations X k ids hn all tag W m ++ lowOutputs X k ids hn all ++
    outerOutputs X k ids W m tag ++ jointOutputs X k ids W m tag ++
    Price.outputs X k ids hn all Plan.narrow ++ Price.outputs X k ids hn all Plan.wide

theorem comparisons_valid (a : Answer ι)
    (ha : a ∈ comparisons X k ids hn all tag W m) : X.Valid a := by
  simp only [comparisons,foundations,List.mem_append] at ha
  rcases ha with ((((((h|h)|h)|h)|h)|h)|h)|h
  · exact three_valid X ids hn all _ tag k a h
  · exact tests_valid X k ids hn all a h
  · exact mixed_valid X k ids hn all a h
  · exact lowOutputs_valid X k ids hn all a h
  · exact outer_valid X k ids W m tag a h
  · exact joint_valid X k ids W m tag a h
  · exact Price.valid X k ids hn all Plan.narrow a h
  · exact Price.valid X k ids hn all Plan.wide a h

variable {s : Finset ι}

theorem early_high (low : Quiet X s (foundations X k ids hn all tag W m)) :
    Quiet X s (highOutputs X k ids hn all) := by
  unfold foundations three at low
  exact low.left.left.left.right.both low.left.right

end SAP.Quantitative.Cutoff
