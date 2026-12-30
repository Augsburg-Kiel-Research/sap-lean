/- Adapted for SAP on Lean 4.37.0. See NOTICE. -/
module

public import Lax610153.PartialDissection
public import Lax610153.GroupSweep
public import Lax610153Proofs.ComponentPieces
public import Lax610153Proofs.AxisTree
public import Lax610153Proofs.TreeGraft

@[expose] public section

/-! The leaves of the partial tree are clipped slabs. Only reflex
positions can be inherited at future regularized intersections. -/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Spines Lax610153.GroupSweep Lax610153.SegmentTrees
open scoped Classical

variable {ι : Type}

export Lax610153.PartialDissection (GroupState CurrentGroups)

end Lax610153Proofs
