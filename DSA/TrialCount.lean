/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Machine
public import DSA.Rounding

@[expose] public section

/-!
# Number of calls of the feasibility test

These are counts of placement trials, before paying for the implementation
of a trial, merging, and maintaining witnesses on the machine tapes.
-/
namespace DSA.Machine

theorem single_pos (a d : ℕ) : 0 < single a d := by unfold single; positivity

theorem single_add (a b d : ℕ) : single (a + b) d = single a d * single b d := by
  simp only [single, add_mul, pow_add]

theorem single_step (d : ℕ) : 2 * (d+1) ≤ single 1 d :=
  Nat.le_self_pow (by simp) _

theorem single_double (a d : ℕ) : 2 * single a d ≤ single (a+1) d := by
  rw [single_add, mul_comm 2]
  exact Nat.mul_le_mul_left _ (le_trans (by omega) (single_step d))

theorem trial_bound {a d k : ℕ} (h : k ≤ single a d) (n : ℕ) :
    (k ^ 2 + 1) * (n * (k ^ 2 + 1)^k) ≤ budget (2*a+2) 1 1 d n := by
  let S := single a d
  have hp := single_pos a d
  have hk : k ≤ S := h
  have hh : k^2 + 1 ≤ 2 ^ (2*S) := by
    calc
      _ ≤ (k+1)^2 := by nlinarith
      _ ≤ (2^S)^2 := Nat.pow_le_pow_left (by
        exact (Nat.succ_le_succ hk).trans Nat.lt_two_pow_self) _
      _ = _ := by rw [mul_comm 2 S, pow_mul]
  have he : 2*S*(k+1) ≤ single (2*a+2) d := by
    rw [show 2*a+2 = (a+1)+(a+1) by omega, single_add]
    apply Nat.mul_le_mul (single_double a d)
    apply le_trans _ (single_double a d)
    change k+1 ≤ 2*S
    change 0 < S at hp
    omega
  calc
    _ = (k^2+1)^(k+1) * n := by rw [pow_succ]; ring
    _ ≤ (2^(2*S))^(k+1) * (n+1) := Nat.mul_le_mul (Nat.pow_le_pow_left hh _) (by omega)
    _ ≤ _ := by
      rw [← pow_mul, budget, one_mul, pow_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)

end DSA.Machine

namespace DSA.Rounding.Grid

open Machine

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Grid} {X : Instance ι}
    {a b d : ℕ} {ids : List ι}

/-- The concrete upper bound from the rounded instance is absorbed in
the doubly exponential factor, with a linear dependence on list length. -/
theorem Covers.trial_count (h : G.Covers X) (hn : ids.Nodup)
    (hm : G.m + 2 ≤ single a d) (hl : 2 ^ G.bits ≤ single b d) :
    let Y := G.rounded X
    Y.allTrials (fun i => G.round (X.height i)) (⌈Y.peak⌉₊ ^ 2) ids ≤
      budget (2*(a+b)+2) 1 1 d ids.length := by
  have hk := h.peak_bound.trans (Nat.mul_le_mul hm hl)
  rw [← single_add] at hk
  exact ((G.integral X).trials hn).trans (trial_bound hk _)

end DSA.Rounding.Grid

namespace DSA.Rounding
open Machine

/-- A concrete O(d log(2d)) count of binary orders of magnitude. -/
def span (a d : ℕ) := (d.log2 + 1) * (a * (d+1))

theorem span_bound {d : ℕ} (hd : 0 < d) (a : ℕ) :
    2 ^ span a d ≤ single a d := by
  rw [span, pow_mul, single]
  apply Nat.pow_le_pow_left
  rw [pow_succ]
  have := Nat.log2_self_le hd.ne'
  omega

variable {ι : Type} [Fintype ι] (X : Instance ι)

/-- The default scale for an empty instance is one. -/
def base (b : ℕ) : ℚ := if X.peak = 0 then 1 else X.peak / 2^b

theorem base_pos (b : ℕ) : 0 < base X b := by
  unfold base
  split
  · exact zero_lt_one
  · rename_i h
    exact div_pos (lt_of_le_of_ne X.peak_nonneg (Ne.symm h)) (by positivity)

def grid (a d : ℕ) (hd : 0 < d) : Grid :=
  ⟨base X (span a d), 2*d, span a d, base_pos _ _, by omega⟩

/-- Input test for the case where the smallest request already suffices. -/
def BoundedRange (a d : ℕ) : Prop :=
  ∀ i, X.peak ≤ X.height i * 2 ^ span a d

theorem covers {a d : ℕ} (hd : 0 < d) (h : BoundedRange X a d) :
    (grid X a d hd).Covers X := by
  constructor
  · intro i
    have hp := (X.pos i).trans_le (X.height_le_peak i)
    simp only [grid, base, ite_eq_right hp.ne']
    exact (div_le_iff₀ (by positivity)).mpr (h i)
  · simp only [grid, base]
    split
    · rename_i h
      rw [h]
      positivity
    · rw [div_mul_cancel₀ _ (by positivity)]

def accuracy (ε : ℚ) := ⌈1 / ε⌉₊

theorem accuracy_pos {ε : ℚ} (he : 0 < ε) : 0 < accuracy ε :=
  Nat.ceil_pos.mpr (one_div_pos.mpr he)

theorem loss_le {ε : ℚ} (he : 0 < ε) : loss (2 * accuracy ε) ≤ 1 + ε := by
  have hp : (0 : ℚ) < accuracy ε := by exact_mod_cast accuracy_pos he
  have h : 1 / (accuracy ε : ℚ) ≤ ε := (one_div_le hp he).mpr (Nat.le_ceil _)
  unfold loss
  push_cast
  apply add_le_add_right
  exact le_trans (le_of_eq (by field_simp)) h

variable [DecidableEq ι]

/-- End-to-end correctness for bounded height range. No witness is passed
to the search, and the guarantee compares to all real placements. -/
theorem boundedRange_algorithm {ε : ℚ} (he : 0 < ε) {a : ℕ}
    (h : BoundedRange X a (accuracy ε)) {ids : List ι} (hn : ids.Nodup)
    (all : ∀ i, i ∈ ids) :
    let d := accuracy ε
    let G := grid X a d (accuracy_pos he)
    let Y := G.rounded X
    (∃ C y, G.solve X ids = some (C, y) ∧ X.Approx (1+ε) (fun i => (y i : ℝ)) C) ∧
    ⌈Y.peak⌉₊ ≤ (2*d+2) * 2 ^ span a d ∧
    (Finset.univ.image Y.height).card ≤ 2*d * span a d + 1 ∧
    Y.allTrials (fun i => G.round (X.height i)) (⌈Y.peak⌉₊ ^ 2) ids ≤
      budget (2*(1+a)+2) 1 1 d ids.length := by
  let G := grid X a (accuracy ε) (accuracy_pos he)
  have hc : G.Covers X := covers X (accuracy_pos he) h
  have hm : G.m + 2 ≤ single 1 (accuracy ε) := by
    refine le_trans ?_ (single_step _)
    change 2 * accuracy ε + 2 ≤ _
    omega
  refine ⟨?_, hc.peak_bound, G.class_bound X, hc.trial_count hn hm (span_bound (accuracy_pos he) a)⟩
  obtain ⟨C,y,hs,hy,hr⟩ := hc.solve_correct hn all
  refine ⟨C,y,hs,hy,?_⟩
  intro T ht
  have hT : 0 ≤ T := by obtain ⟨_,hz⟩ := ht; exact hz.nonneg
  exact (hr T ht).trans (mul_le_mul_of_nonneg_right
    (by change (loss (2 * accuracy ε) : ℝ) ≤ _; exact_mod_cast loss_le he) hT)

end DSA.Rounding
