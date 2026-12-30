/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostSigned
public import SAP.Dyadic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

namespace Runs
variable {a b : Ω → ℤ} {s : Ω → ℚ}

theorem leZ (h : Runs e a) (k : Runs e b) : Runs e (fun x => decide (a x ≤ b x)) :=
  ((h.subZ k).toNat.equal (.const 0)).congr fun x => decide_eq_decide.mpr (by omega)

theorem ltZ (h : Runs e a) (k : Runs e b) : Runs e (fun x => decide (a x < b x)) :=
  (k.leZ h).compl.congr fun x => decide_eq_decide.mpr (by omega)

theorem zpow (h : Runs e s) (k : Runs e a) : Runs e (fun x => s x ^ a x) := by
  apply ((k.ltZ (.const 0)).branch (h.pow k.minusPart).inv (h.pow k.toNat)).congr
  intro x
  split
  · have eq : a x = -((-(a x)).toNat : ℤ) := by omega
    exact (by rw [← zpow_natCast,← zpow_neg,← eq])
  · rw [← zpow_natCast,show ((a x).toNat:ℤ) = a x by omega]

theorem pow2 (h : Runs e a) : Runs e (fun x => Tiny.pow2 (a x)) :=
  (Runs.const 2).zpow h

theorem guess (h : Runs e s) : Runs e (fun x => Tiny.guess (s x)) :=
  (h.call (binary_log_two.comp (intBin_natAbs.comp rat_num))).fromParts
    (h.call (binary_log_two.comp rat_den))

theorem level (h : Runs e s) : Runs e (fun x => Tiny.level (s x)) :=
  (h.guess.pow2.le h).branch h.guess (h.guess.subZ (.const 1))

end Runs
end SAP.Runtime
