/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Quantitative

@[expose] public section

/-!
# The seven common-cut scales in the small tall-profit case

The scale scores telescope. It suffices to control the first moment of the
number of spine tasks a surviving task touches, regardless of the total
number of marks.
-/
noncomputable section
namespace SAP.Quantitative

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def hit (B m : ℝ) : ℝ := max 0 (min (m/B) (1-m/B))

theorem hit_double (m B : ℝ) (hm : 0 ≤ m) (hB : 0 < B) :
    hit (2*B) m = min 1 (m/B) - min 1 (m/(2*B)) := by
  have hx := div_nonneg hm hB.le
  rw [hit, show m / (2 * B) = m / B / 2 by rw [div_div, mul_comm]]
  rcases le_total (m/B) 1 with h | h
  · rw [min_eq_right h, min_eq_right (show m/B/2 ≤ 1 by linarith),
      min_eq_left (show m/B/2 ≤ 1-m/B/2 by linarith),
      max_eq_right (by linarith : 0 ≤ m/B/2)]
    ring
  · rw [min_eq_left h, min_eq_right (show 1-m/B/2 ≤ m/B/2 by linarith)]
    rcases le_total (m/B/2) 1 with h' | h'
    · rw [min_eq_right h', max_eq_right (by linarith : 0 ≤ 1-m/B/2)]
    · rw [min_eq_left h', max_eq_left (by linarith : 1-m/B/2 ≤ 0), sub_self]

theorem hit_sum (n : ℕ) {m : ℝ} (hm : 1 ≤ m) :
    (∑ j ∈ range n, hit (2^(j+1)) m) = 1 - min 1 (m/2^n) := by
  induction n with
  | zero => simp [min_eq_left hm]
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ, mul_comm ((2:ℝ)^n) 2,
      hit_double m _ (by linarith) (by positivity)]
    ring

variable {ι : Type} (s : Finset ι) (w : ι → ℝ) (k m : ι → ℕ)

/-- Profit assigned to the middle mark, averaged over shifts of a block of
size `2^(j+1)`. -/
def assigned (j : ℕ) : ℝ := ∑ i ∈ s, w i * hit (2^(j+1)) (m i)

def moment : ℝ := ∑ i ∈ s, w i * k i

def tail : ℝ := ∑ i ∈ s, w i * max ((k i : ℝ)-4) 0

theorem moment_le (hw : ∀ i ∈ s, 0 ≤ w i) :
    moment s w k ≤ tail s w k + 4*(∑ i ∈ s, w i) := by
  unfold moment tail
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have ht := mul_le_mul_of_nonneg_left (le_max_left ((k i : ℝ)-4) 0) (hw i hi)
  linarith only [ht]

theorem seven_scales (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ i ∈ s, 1 ≤ m i ∧ m i ≤ 2*k i) :
    ∃ j ∈ range 7, ((∑ i ∈ s, w i) - 2*moment s w k/128)/7 ≤ assigned s w m j := by
  apply exists_le_of_sum_le (show (range 7).Nonempty from ⟨0, mem_range.mpr (by decide)⟩)
  rw [sum_const, card_range, nsmul_eq_mul]
  unfold assigned moment
  rw [sum_comm]
  simp only [← mul_sum]
  have low : (∑ i ∈ s, w i) - (2/128) * ∑ i ∈ s, w i * (k i : ℝ) ≤
      ∑ i ∈ s, w i * ∑ j ∈ range 7, hit (2^(j+1)) (m i) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have hm' : (1:ℝ) ≤ m i := by exact_mod_cast (hm i hi).1
    have hk' : (m i : ℝ) ≤ 2*k i := by exact_mod_cast (hm i hi).2
    rw [hit_sum 7 hm']
    have h := min_le_right (1:ℝ) ((m i : ℝ)/2^7)
    have h' : min 1 ((m i : ℝ)/2^7) ≤ (2/128 : ℝ)*k i := by linarith only [h, hk']
    have hu := mul_le_mul_of_nonneg_left h' (hw i hi)
    linarith only [hu]
  norm_num
  linarith only [low]

/-- Normalized profits before the two-row deletion. -/
structure Mass where
  H : ℝ
  M : ℝ
  I : ℝ
  J : ℝ
  S : ℝ
  nonneg : 0 ≤ H
  total : H+M+I+J+S = 3

namespace Mass

variable (q : Mass)

def A : ℝ := q.M/2+q.I+q.J+q.S

def B : ℝ := q.H+q.M/2+q.I+q.S

def C : ℝ := q.H+q.M+q.J

structure Near : Prop where
  a : q.A ≤ 2+b
  b' : q.B ≤ 2+b
  c : q.C ≤ 2+b

theorem sum : q.A + q.B + q.C = 6 := by
  unfold A B C
  linarith only [q.total]

variable {q}

theorem Near.a_low (h : q.Near) : 2-2*b ≤ q.A := by linarith only [h.b', h.c, q.sum]

theorem Near.b_low (h : q.Near) : 2-2*b ≤ q.B := by linarith only [h.a, h.c, q.sum]

theorem Near.c_low (h : q.Near) : 2-2*b ≤ q.C := by linarith only [h.a, h.b', q.sum]

theorem Near.J_bounds (h : q.Near) : q.H - 3*b ≤ q.J ∧ q.J ≤ q.H + 3*b := by
  have eq : q.B - q.A = q.H - q.J := by unfold A B; ring
  constructor <;> linarith only [eq,h.a,h.b',h.a_low,h.b_low]

theorem Near.medium (h : q.Near) :
    2-4*b ≤ q.M+2*q.H ∧ q.M+2*q.H ≤ 2+4*b := by
  have low := h.a_low
  have high := h.a
  unfold A at low high
  constructor <;> linarith only [q.total,low,high]

end Mass

def E : ℝ := 1 / 2^30

def spinePeriod : ℝ := 2^27

def oneSide : ℝ := 1 / 2^12

def deletions : ℝ :=
  8*E/oneSide + 4*(2*E + 6/spinePeriod)/oneSide + 4*E + 4*E*116 +
    2*E*116*(12000+32000)

theorem deletion_budget : deletions < 11/1000 := by
  norm_num [deletions, E, oneSide, spinePeriod]

/-- The subfamily surviving the common-cut deletions, with the estimates
needed from the one-sided comparisons. -/
structure Leaves (ι : Type) (q : Mass) where
  s : Finset ι
  profit : ι → ℝ
  touches : ι → ℕ
  marks : ι → ℕ
  rows : ℝ
  leaves : ℝ
  nonneg : ∀ i ∈ s, 0 ≤ profit i
  count : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2*touches i
  medium : q.M - (1/2^32 + 6*b) ≤ rows
  kept : q.I + q.J + q.S - deletions ≤ ∑ i ∈ s, profit i
  subset : (∑ i ∈ s, profit i) ≤ q.I + q.J + q.S

namespace Leaves

variable {q : Mass} (t : Leaves ι q)

def shiftScore : ℝ := t.rows - (2+E)/spinePeriod +
  (99/100)/(2*spinePeriod)*tail t.s t.profit t.touches

def leafScore : ℝ := (t.rows+t.leaves)/2 + (1-1/2^9)*(∑ i ∈ t.s, t.profit i)

def blockScore (j : ℕ) : ℝ := t.rows - t.leaves + assigned t.s t.profit t.marks j / 4

theorem rows_lower (h : q.Near) (hh : q.H ≤ 1/2^32) : 2-E ≤ t.rows := by
  have hM := h.medium.1
  have ht := t.medium
  norm_num [E,b] at ht hM hh ⊢
  linarith only [ht,hM,hh]

theorem survivors_lower (h : q.Near) : 1-E-11/1000 ≤ ∑ i ∈ t.s, t.profit i := by
  have hM := h.medium.2
  have hdel := deletion_budget
  norm_num [E,b] at hM ⊢
  linarith only [t.kept,hdel,q.total,hM,q.nonneg]

theorem survivors_upper (h : q.Near) (hh : q.H ≤ 1/2^32) :
    (∑ i ∈ t.s, t.profit i) ≤ 1+E := by
  have hM := h.medium.1
  norm_num [E,b] at hM hh ⊢
  linarith only [t.subset,q.total,hM,hh]

theorem first_moment (h : q.Near) (hh : q.H ≤ 1/2^32) (ht : t.shiftScore ≤ 2+b) :
    moment t.s t.profit t.touches < 9 := by
  have hu := t.survivors_upper h hh
  have hr := t.rows_lower h hh
  have ht' := moment_le t.s t.profit t.touches t.nonneg
  norm_num [shiftScore, E, spinePeriod, b] at ht hr hu
  linarith only [ht,ht',hr,hu]

theorem leaf_bound (h : q.Near) (hh : q.H ≤ 1/2^32) (ht : t.leafScore ≤ 2+b) :
    t.leaves < 27/1000 := by
  have hl := t.survivors_lower h
  have hr := t.rows_lower h hh
  norm_num [leafScore,E,b] at ht hl hr
  linarith only [ht,hl,hr]

theorem gain (h : q.Near) (hh : q.H ≤ 1/2^32) :
    2+b < t.shiftScore ∨ 2+b < t.leafScore ∨ ∃ j ∈ range 7, 2+b < t.blockScore j := by
  by_cases ht : t.shiftScore ≤ 2+b
  · by_cases hl : t.leafScore ≤ 2+b
    · obtain ⟨j,hj,hj'⟩ := seven_scales t.s t.profit t.touches t.marks t.nonneg t.count
      refine Or.inr (Or.inr ⟨j,hj,?_⟩)
      have hr := t.rows_lower h hh
      have hs := t.survivors_lower h
      have hm := t.first_moment h hh ht
      have hv := t.leaf_bound h hh hl
      norm_num [blockScore,b,E] at hr hs ⊢
      linarith only [hr,hs,hm,hv,hj']
    · exact Or.inr (Or.inl (lt_of_not_ge hl))
  · exact Or.inl (lt_of_not_ge ht)

end Leaves
end SAP.Quantitative
