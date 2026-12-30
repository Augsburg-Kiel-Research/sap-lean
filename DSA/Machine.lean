/-
Adapted from Uniform/Frontier/Tidy.lean in Alimi-Moemke-Research/wtap-lean,
commit 6df0fc79ac653f3561065491e1ebe4af4421e2c4, under Apache 2.0.
Authors of WTAP: Morteza Alimi, Jarosław Byrka and Tobias Mömke.
Changes by the DSA project: use an explicit parameter-dependent budget
and a uniform exponent. See NOTICE and LICENSE.
-/
module

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DSA.Machine
open Turing.MultiTapeTM Cslib Cslib.Encoding

abbrev Tape := List Bool

/-- Single exponential in O(d log(2d)) for d ≥ 1. -/
def single (a d : ℕ) := (2 * (d + 1)) ^ (a * (d + 1))

/-- The factor 2^(2^O(d log(2d))) times a uniform polynomial. -/
def budget (a c b d n : ℕ) := b * (2 ^ single a d * (n + 1) ^ c)

def bound (param : Tape → ℕ) (a c b : ℕ) (w : Tape) := budget a c b (param w) w.length

/-- The function computing the parameter is used in the time bound only.
There is just one machine for all input strings and all accuracies. -/
def EPTASCost (param : Tape → ℕ) (f : Tape → Tape) : Prop :=
  ∃ a c b : ℕ, ComputableTidilyInTimeAndSpace f encBits encBits
    (bound param a c b) (bound param a c b)

/-- Cleaning all work tapes leaves the two exponents unchanged. -/
theorem tidy {f : Tape → Tape} {param : Tape → ℕ} {a c b : ℕ}
    (h : ComputableInTimeAndSpace f encBits encBits
      (bound param a c b) (bound param a c b)) :
    ∃ B, ComputableTidilyInTimeAndSpace f encBits encBits
      (bound param a c B) (bound param a c B) := by
  obtain ⟨k, hm⟩ := h.exists_computableTidilyInTimeAndSpace
  have pos (x : Tape) : 1 ≤ 2 ^ single a (param x) * (x.length + 1) ^ c :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨(5 + k) * b + k, hm.mono ?_ ?_⟩
  · intro x
    unfold bound budget
    generalize he : 2 ^ single a (param x) * (x.length + 1) ^ c = m
    have hp := pos x
    rw [he] at hp
    nlinarith [Nat.zero_le (k*b*m), Nat.mul_le_mul_left k hp]
  · intro x
    unfold bound budget
    generalize he : 2 ^ single a (param x) * (x.length + 1) ^ c = m
    have hp := pos x
    rw [he] at hp
    nlinarith [Nat.zero_le (b*m), Nat.mul_le_mul_left k hp]

/-- Every fixed polynomial-time subroutine can use the same parameter
function, including on malformed inputs. -/
theorem of_polyTime (param : Tape → ℕ) {f : Tape → Tape}
    (h : ComputableInPolyTime f encBits encBits) : EPTASCost param f := by
  obtain ⟨t, s, ht, hs, hm⟩ := h.exists_bounds
  obtain ⟨b, c, hb⟩ := polynomiallyBounded_iff_le.mp (ht.add hs)
  have both (w : Tape) : t w.length + s w.length ≤ bound param 0 c b w := by
    refine (hb w.length).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  exact ⟨0, c, tidy (b := b) (hm.mono (fun w => (Nat.le_add_right _ _).trans (both w))
    (fun w => (Nat.le_add_left _ _).trans (both w)))⟩

end DSA.Machine
