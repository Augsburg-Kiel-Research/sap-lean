/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGProblem
public import SAP.Guarantee
public import OAI.Computability.UniqueGames.Theorem

@[expose] public section

/-! # NP-hardness of approximating uniform storage allocation -/

namespace SAP.Lower
open Cslib.Complexity Turing.MultiTapeTM Tape

theorem binary_gap : BinaryGapTheorem :=
  OAI.UniqueGamesTheorem.theorem11

/-- NP-hardness in the full half-open range of approximation factors.
The input has integer data bounded polynomially in its number of tasks
and a linear bound on the number of slots. -/
theorem np_hard {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819) :
    PromiseProblem.NPHard queryCode (gapProblem ρ hρ) :=
  gap_hard binary_gap hρ hu

theorem np_hard_168 :
    PromiseProblem.NPHard queryCode (gapProblem (168/167) (by norm_num)) :=
  np_hard (by norm_num) (by norm_num)

/-- A polynomial-time algorithm returning the chosen tasks forces P = NP.
The comparison and the returned tasks both allow real-address packings. -/
theorem P_eq_NP_of_approx {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819)
    {alg : Output → List Bool} (ha : ApproxMask ρ alg)
    (ht : ComputableInPolyTime alg outputCode (encList encBool)) : P encBits = NP encBits :=
  gap_collapse binary_gap hρ hu ha ht

end SAP.Lower

namespace SAP
open Cslib.Complexity Turing.MultiTapeTM

/-- The lower bound in the same machine model and encoding as the
approximation theorem. The selection bits alone suffice for the reduction. -/
theorem inapproximability {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819)
    (h : PolynomialApprox ρ) : P encBits = NP encBits := by
  obtain ⟨_,ha,ht⟩ := h.mask
  exact Lower.P_eq_NP_of_approx hρ hu ha ht

end SAP
