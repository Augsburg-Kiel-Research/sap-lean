/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeUnknownRows

@[expose] public section

/-!
# Reduction to short marked tasks

The input trials are fixed before the comparison is supplied. When
neither sweep improves the benchmark, the total accounting loss from
both exterior bands and the long or one-sided tasks is explicit.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows
attribute [local irreducible] Path.Sweep.weak Shadow.cap

variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (k : ℕ)
    (s : Finset ι) (y : ι → ℝ)

def permit (i : ι) := decide (i ∈ smallInput X k)

theorem permit_rows (i : ι) (hi : i ∈ (pushed X k s y).tasks) : permit X k i = false :=
  decide_eq_false (disjoint_left.mp (disjoint_input X k s y) hi)

theorem permit_small (i : ι) (hi : i ∈ (classes X k s).small) : permit X k i :=
  decide_eq_true (small_sub X k s hi)

theorem cap_loss (hy : X.Fits s y) (hp : 0 < X.value s)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (hm : ((classes X k s).mass hp).M - 6*b ≤
      3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ))
    (low : 3/(X.value s:ℝ)*(X.value (Shadow.cap X (permit X k)).tasks:ℝ) ≤ 2+b) :
    3/(X.value s:ℝ)*((X.value (classes X k s).small:ℝ)-X.value (middleSmall X k s y)) ≤
      4*E/oneSide := by
  let v := (classes X k s).small
  let u := edgeWidth X k
  let l := v.filter (fun i => y i < u)
  let r := v.filter (fun i => (X.capacity:ℝ) - u < y i + X.height i)
  have he : X.value v ≤ X.value (middleSmall X k s y) + X.value l + X.value r := by
    unfold middleSmall l r Instance.value
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : Interior X y u i
    · rw [ite_eq_left h]; split_ifs <;> linarith only [X.profit_nonneg i]
    · rw [ite_eq_right h]
      unfold Interior at h
      split_ifs <;> try linarith only [X.profit_nonneg i]
      exact False.elim (h ⟨le_of_not_gt (by assumption),le_of_not_gt (by assumption)⟩)
  have hx : rowSet X k s y ∪ v ⊆ s :=
    union_subset (fun _ hi => (row_mem X k s y hi).1)
      (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1)
  have hd : Disjoint (rowSet X k s y) v :=
    disjoint_left.mpr fun _ hj hi => (mem_filter.mp hi).2 (row_mem X k s y hj).2
  have hv := row_near X k s y hy
  have hb : 2-3/4*E ≤ 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ) := by
    have ha := hn.medium.1
    norm_num [b,E] at ha hm ⊢
    linarith only [ha,hh,hm]
  have hw : 0 ≤ 3/(X.value s:ℝ) := div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)
  have hl : l ⊆ v := filter_subset _ _
  have hr : r ⊆ v := filter_subset _ _
  have h₁ := exterior_low _ hv.flush (permit_rows X k s y)
    (fun i hi => permit_small X k s i (hr hi)) (hv.above (hd.mono_right hr)
    (hy.restrict ((union_subset_union_right hr).trans hx))
    (fun _ hi => (mem_filter.mp hi).2)) hw hb low
  have h₂ := exterior_low _ hv.flush.swapRows (permit_rows X k s y)
    (fun i hi => permit_small X k s i (hl hi)) (hv.reversed_above (hd.mono_right hl)
    (hy.restrict ((union_subset_union_right hl).trans hx))
    (fun _ hi => (mem_filter.mp hi).2)) hw hb low
  have hle := Rat.cast_le (K := ℝ) |>.mpr he
  rw [Rat.cast_add,Rat.cast_add] at hle
  unfold v at hle
  norm_num [oneSide] at h₁ h₂ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hle hw]

end SAP.Quantitative.Cutoff
