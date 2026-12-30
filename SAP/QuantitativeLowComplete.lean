/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadSearch

@[expose] public section

/-!
# Complete search when the tall class is small

The menu depends only on the instance, its enumeration and the cutoff.
The reference packing may have arbitrary real addresses. Both the
covering inequality and feasibility hold without assuming any geometric
comparison oracle.
-/
namespace SAP.Quantitative
open Finset
variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι)

namespace Trim
open Time
variable (all : Finset ι)

def wideSolvers : Solvers ι := fun A n =>
  Broad.solve (A.D X all) X (A.test X all) (A.left.extent X) n
    (Zone.values X A.p A.q A.d ∪ possible X A.p A.q A.d)

def slabs := search X all (withShort X all (wideSolvers X all))

theorem slabs_spec : Slab X all (slabs X all) :=
  WideVolume.slab X all _ (fun _ _ h => Broad.wide h)

end Trim

namespace Cutoff
variable (k : ℕ) (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)

def lowOutputs : List (Answer ι) :=
  let jobs := smallInput X k
  let T := Cells.Fixed.schedule X ids hi all
  lowMenu X k T (Trim.menu X jobs (Trim.slabs X jobs)) ++ firstOutputs X k ids hi all

theorem lowOutputs_valid (a : Answer ι) (ha : a ∈ lowOutputs X k ids hi all) :
    X.Valid a := by
  rcases List.mem_append.mp ha with h|h
  · exact low_valid X k _ _ (Trim.menu_sound _ _ _) a h
  · exact first_valid X k ids hi all a h

theorem low_complete (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s)
    (hp : 0 < X.value s) (hn : ((classes X k s).mass hp).Near)
    (hh : ((classes X k s).mass hp).H ≤ 1/2^32) :
    ∃ score, Covers X s (lowOutputs X k ids hi all) score ∧ 2+b < score := by
  obtain ⟨y,hy⟩ := hs
  exact low_slab X k s y (Cells.Fixed.schedule X ids hi all) h hy hp ids hi all hn hh
    (Trim.slabs_spec X (smallInput X k))

end Cutoff
end SAP.Quantitative
