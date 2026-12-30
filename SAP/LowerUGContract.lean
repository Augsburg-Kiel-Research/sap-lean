/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.TM2.Recoding
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import OAI.Computability.UniqueGames.Model
public import SAP.LowerTapeApprox

@[expose] public section

namespace SAP.Lower.Tape

/-- Statement of the external theorem, with the original TM2 cost bound
and binary formula parser. -/
def BinaryGapTheorem : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
    Nonempty (OAI.UniqueGamesTheorem.Explicit.MachineOutputContract.BinaryGapReduction ε δ)

end SAP.Lower.Tape
