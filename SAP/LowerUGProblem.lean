/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGBridge
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

@[expose] public section

/-! # The standard CSLib promise-problem formulation of SAP hardness -/

namespace SAP.Lower.Tape
open Cslib.Complexity Turing.MultiTapeTM

/-- An instance is a list of integer tasks with a capacity and a rational
threshold. A yes-instance has a feasible value strictly above the threshold
times the factor. Every feasible value of a no-instance is at most the
threshold. Real addresses are allowed for all feasibility tests. -/
def gapProblem (ρ : ℝ) (hρ : 1 ≤ ρ) : PromiseProblem Query where
  yes := {q | RealYes ρ q}
  no := {q | No q}
  disjoint := Set.disjoint_left.mpr fun _ hy hn => real_disjoint hρ hy hn

theorem gap_hard (h : BinaryGapTheorem) {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819) :
    PromiseProblem.NPHard queryCode (gapProblem ρ hρ) := by
  intro α E A hA
  obtain ⟨r,hr,hy,hn⟩ := lower_bound h hρ hu α E A (mem_NP.mp hA)
  exact ⟨r,hr,fun x hx => hy x hx,fun x hx => hn x hx⟩

theorem gap_in_P {ρ : ℝ} (hρ : 1 ≤ ρ) {alg : Output → ℚ} (ha : ApproxValue ρ alg)
    (ht : ComputableInPolyTime alg outputCode encRat) : gapProblem ρ hρ ∈ PromiseP queryCode :=
  mem_PromiseP_iff.mpr ⟨classify alg,classify_time ht,fun q => (distinguishes hρ ha q).1,
    fun q => (distinguishes hρ ha q).2⟩

theorem gap_collapse (h : BinaryGapTheorem) {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819)
    {alg : Output → List Bool} (ha : ApproxMask ρ alg)
    (ht : ComputableInPolyTime alg outputCode (encList encBool)) :
    P encBits = NP encBits :=
  (gap_hard h hρ hu).P_eq_NP_of_mem_PromiseP (gap_in_P hρ ha.value (profit_time ht)) encBits

end SAP.Lower.Tape
