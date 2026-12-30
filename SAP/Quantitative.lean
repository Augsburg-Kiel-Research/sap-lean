/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite cutoffs for the quantitative SAP comparisons

The cutoffs are represented by exponents. No proof unfolds a power with
exponent `2^223` into a numeral. The averaging statement applies directly
to the heights divided by capacity and to unscaled profits.
-/

noncomputable section
namespace SAP.Quantitative

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def b : ℝ := 1 / 2^127

def f : ℝ := 1 / 2^150

def ratio : ℝ := 3/2 - 1/2^128

def target : ℝ := 2 + 9/10 * b

theorem ratio_pos : 0 < ratio := by norm_num [ratio]

theorem target_pos : 0 < target := by norm_num [target, b]

theorem ratio_mul_target : (3 : ℝ) ≤ ratio * target := by
  norm_num [ratio, target, b]

theorem ratio_of_target {opt val : ℝ} (hopt : 0 ≤ opt) (h : target * opt ≤ 3 * val) :
    opt ≤ ratio * val := by
  have h₁ := mul_le_mul_of_nonneg_right ratio_mul_target hopt
  have h₂ := mul_le_mul_of_nonneg_left h ratio_pos.le
  linarith only [h₁, h₂]

/-- Comparison errors are paid before inverse sampling probabilities.
Here `part` is the unnormalized retained profit. -/
theorem ideal_score_le {opt part val score : ℝ} (ho : 0 < opt)
    (hp : (3-f) * opt ≤ 3 * part)
    (hs : (score - 2^16*f) * part ≤ 3 * val)
    (hv : 3 * val < target * opt) : score ≤ 2 + b := by
  have hp0 : 0 < part := by
    have := mul_pos (show 0 < 3-f by norm_num [f]) ho
    linarith only [this, hp]
  have hc : target * 3 ≤ (2+b-2^16*f) * (3-f) := by norm_num [target, b, f]
  have h₁ := mul_le_mul_of_nonneg_right hc ho.le
  have h₂ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 2+b-2^16*f by norm_num [b, f])
  by_contra! h
  have h₃ := mul_lt_mul_of_pos_right (sub_lt_sub_right h (2^16*f)) hp0
  linarith only [h₁, h₂, h₃, hs, hv]

def trials : ℕ := 2^152

def exponent : ℕ → ℕ
  | 0 => 4
  | k+1 => 2 * exponent k + 602 + 2^224

def dyadic (m : ℕ) : ℝ := (1/2 : ℝ)^m

def sigma : ℝ := dyadic (2^223)

def d (k : ℕ) : ℝ := dyadic (exponent k)

def r (k : ℕ) : ℝ := f^4 * d k ^ 2

def R (k : ℕ) : ℝ := sigma * r k

def mu (k : ℕ) : ℝ := sigma^2 * r k

theorem dyadic_pos (m : ℕ) : 0 < dyadic m := by unfold dyadic; positivity

theorem dyadic_anti : StrictAnti dyadic := by
  apply strictAnti_nat_of_succ_lt
  intro n
  unfold dyadic
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

theorem sigma_pos : 0 < sigma := dyadic_pos _

theorem sigma_lt_one : sigma < 1 := by
  have h := dyadic_anti (show 0 < (2:ℕ)^223 by positivity)
  exact lt_of_lt_of_eq h (by norm_num [dyadic])

theorem d_pos (k : ℕ) : 0 < d k := dyadic_pos _

theorem d_zero : d 0 = 1/16 := by norm_num [d, exponent, dyadic]

theorem d_anti : StrictAnti d := by
  apply strictAnti_nat_of_succ_lt
  intro k
  apply dyadic_anti
  rw [exponent]
  omega

theorem d_le (k : ℕ) : d k ≤ 1/16 := (d_anti.antitone (Nat.zero_le k)).trans_eq d_zero

theorem r_pos (k : ℕ) : 0 < r k := by
  have := d_pos k
  unfold r f
  positivity

theorem R_pos (k : ℕ) : 0 < R k := mul_pos sigma_pos (r_pos k)

theorem mu_pos (k : ℕ) : 0 < mu k := mul_pos (pow_pos sigma_pos _) (r_pos k)

theorem cutoffs (k : ℕ) : mu k < R k ∧ R k < r k ∧ r k < d k := by
  have h := mul_lt_of_lt_one_left (R_pos k) sigma_lt_one
  rw [R, ← mul_assoc, ← sq] at h
  refine ⟨h, mul_lt_of_lt_one_left (r_pos k) sigma_lt_one, ?_⟩
  have h1 := mul_lt_of_lt_one_left (pow_pos (d_pos k) 2)
    (show f^4 < 1 by norm_num [f])
  refine h1.trans ?_
  rw [sq]
  exact mul_lt_of_lt_one_left (d_pos k) ((d_le k).trans_lt (by norm_num))

theorem dyadic_add (m n : ℕ) : dyadic (m+n) = dyadic m * dyadic n := pow_add _ _ _

theorem dyadic_mul (m n : ℕ) : dyadic (m*n) = dyadic m ^ n := pow_mul _ _ _

theorem next_cutoff (k : ℕ) : d (k+1) = mu k / 4 := by
  have he : exponent (k+1) = 2^223 * 2 + (150 * 4 + exponent k * 2) + 2 := by
    rw [exponent]
    omega
  have hf : dyadic 150 = f := by rw [dyadic, one_div_pow]; rfl
  have h₂ : dyadic 2 = 1/4 := by norm_num [dyadic]
  unfold d
  rw [he, dyadic_add, dyadic_add, dyadic_add, dyadic_mul, dyadic_mul, dyadic_mul, hf, h₂]
  unfold mu sigma r d
  ring

/-- Heights are relative to the original capacity. The residual test is open
at both endpoints, while the height test includes the right endpoint. -/
def Discard (k : ℕ) (h : ℝ) : Prop :=
  (mu k < h ∧ h ≤ d k) ∨ (R k < 1-h ∧ 1-h < 2*d k)

instance (k : ℕ) (h : ℝ) : Decidable (Discard k h) := by unfold Discard; infer_instance

theorem disjoint_cutoffs {k j : ℕ} (hj : k < j) {h : ℝ}
    (hk : Discard k h) (hl : Discard j h) : False := by
  have h₁ := d_anti.antitone (show k+1 ≤ j from hj)
  rw [next_cutoff] at h₁
  have h₂ := (cutoffs k).1
  have h₃ := d_le k
  have h₄ := d_le j
  have h₅ := d_pos j
  rcases hk with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hl with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

theorem retained_class {k : ℕ} {h : ℝ} (hk : ¬ Discard k h) :
    h ≤ mu k ∨ 1-h ≤ R k ∨ (d k < h ∧ h ≤ 1 - 2*d k) := by
  by_cases hs : h ≤ mu k
  · exact Or.inl hs
  by_cases ht : 1-h ≤ R k
  · exact Or.inr (Or.inl ht)
  refine Or.inr (Or.inr ⟨lt_of_not_ge (fun hh => hk (Or.inl ⟨lt_of_not_ge hs,hh⟩)), ?_⟩)
  have := le_of_not_gt (fun hm => hk (Or.inr ⟨lt_of_not_ge ht,hm⟩))
  linarith

theorem discarded_once (s : Finset ℕ) (h w : ℝ) (hw : 0 ≤ w) :
    (∑ k ∈ s, if Discard k h then w else 0) ≤ w := by
  by_cases he : ∃ k ∈ s, Discard k h
  · obtain ⟨k, hk, hd⟩ := he
    rw [sum_eq_single_of_mem k hk, ite_eq_left hd]
    intro j _ hj
    apply ite_eq_right
    intro he'
    rcases lt_or_gt_of_ne hj with hj' | hj'
    · exact disjoint_cutoffs hj' he' hd
    · exact disjoint_cutoffs hj' hd he'
  · push Not at he
    rw [sum_eq_zero (fun i hi => ite_eq_right (he i hi))]
    exact hw

variable {ι : Type} (tasks : Finset ι) (height profit : ι → ℝ)

def retained (k : ℕ) := tasks.filter fun i => ¬ Discard k (height i)

/-- Out of the fixed list of `2^152` cutoffs, there is one retaining
profit at least `(3-f)/3` of the total. -/
theorem good_cutoff (hp : ∀ i ∈ tasks, 0 ≤ profit i) :
    ∃ k ∈ range trials, (3-f) * (∑ i ∈ tasks, profit i) ≤
      3 * ∑ i ∈ retained tasks height k, profit i := by
  let loss (k : ℕ) := ∑ i ∈ tasks, if Discard k (height i) then profit i else 0
  let total := ∑ i ∈ tasks, profit i
  have ht : 0 ≤ total := sum_nonneg hp
  have hsum : ∑ k ∈ range trials, loss k ≤ total := by
    unfold loss
    rw [sum_comm]
    exact sum_le_sum (fun i hi => discarded_once _ _ _ (hp i hi))
  have hn : (range trials).Nonempty := ⟨0, mem_range.mpr (by unfold trials; positivity)⟩
  have havg : ∑ k ∈ range trials, loss k ≤ ∑ _k ∈ range trials, f / 3 * total := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    refine hsum.trans (le_mul_of_one_le_left ht ?_)
    norm_num [trials, f]
  obtain ⟨k, hk, hcost⟩ := exists_le_of_sum_le hn havg
  have hpart : (∑ i ∈ retained tasks height k, profit i) + loss k = total := by
    unfold retained loss total
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : Discard k (height i) <;> simp [h]
  refine ⟨k,hk,?_⟩
  change (3-f) * total ≤ _
  linarith only [hcost, hpart]

end SAP.Quantitative
