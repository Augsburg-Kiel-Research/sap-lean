/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRowTrials

@[expose] public section

/-!
# Applying the low-tall-profit trials at the original cutoff

Only the comparison undergoes the small-task deletions. The trial
uses every input task below the cutoff and the original flush rows.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows

variable {ι : Type} (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)

theorem medium_upper (hp : 0 < X.value s) (hn : ((classes X k s).mass hp).Near) :
    3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ) ≤ 2+E := by
  let q := (classes X k s).mass hp
  have hm : q.M ≤ 2+E := by
    have hu := hn.medium.2
    have he : 4*b ≤ E := by norm_num [b,E]
    change q.M + 2*q.H ≤ 2+4*b at hu
    linarith only [hu,he,q.nonneg]
  have sub : (pushed X k s y).tasks ⊆ (classes X k s).M := filter_subset _ _
  apply le_trans (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (X.value_mono sub)) _)
  · rw [div_mul_eq_mul_div]
    exact hm
  · exact div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)

theorem small_eq (hp : 0 < X.value s) :
    let q := (classes X k s).mass hp
    q.I + q.J + q.S = 3/(X.value s:ℝ)*(X.value (classes X k s).small:ℝ) := by
  let P := classes X k s
  have h : X.value P.I + X.value P.J + X.value P.S = X.value P.small := by
    change P.X.value P.I + P.X.value P.J + P.X.value P.S = P.X.value P.small
    linarith only [P.near_far,P.split_near]
  change 3*(X.value P.I:ℝ)/X.value s + 3*(X.value P.J:ℝ)/X.value s +
    3*(X.value P.S:ℝ)/X.value s = 3/(X.value s:ℝ)*(X.value P.small:ℝ)
  rw [← h,Rat.cast_add,Rat.cast_add,← add_div,← add_div,← mul_add,← mul_add,
    div_mul_eq_mul_div]

variable [Fintype ι] [LinearOrder ι]

def smallInput := univ.filter (fun i => ¬ D k * X.capacity ≤ X.height i)

omit [LinearOrder ι] in
theorem small_sub : (classes X k s).small ⊆ smallInput X k :=
  fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2⟩

omit [LinearOrder ι] in
theorem disjoint_input : Disjoint (pushed X k s y).tasks (smallInput X k) :=
  disjoint_left.mpr fun _ hj hi => (mem_filter.mp hi).2 (row_mem X k s y hj).2

/-- The properties still to be obtained from the exceptional-task bounds
and the density-prefix trials. -/
structure Remaining (u : Finset ι) : Prop where
  subset : u ⊆ (classes X k s).small
  inside : ∀ i ∈ u, Interior X y (edgeWidth X k) i
  loss : 3/(X.value s:ℝ)*((X.value (classes X k s).small:ℝ) - X.value u) ≤ deletions
  marked : ∀ i ∈ u, ∃ t ∈ samples X (smallInput X k) (pushed X k s y), X.Active i t
  opposite : ∀ i ∈ u, Opposite X (pushed X k s y) i
  short : ∀ i ∈ u, (touched X (pushed X k s y) i).card ≤ 2^27
  spread : Bands.Spread X (pushed X k s y) u

theorem survivors {u : Finset ι} (hp : 0 < X.value s) (hy : X.Fits s y)
    (hn : ((classes X k s).mass hp).Near)
    (hm : ((classes X k s).mass hp).M - 6*b ≤ 3*(X.value (pushed X k s y).tasks:ℝ)/X.value s)
    (h : Remaining X k s y u) :
    Survivors X (pushed X k s y) (smallInput X k) u ((classes X k s).mass hp)
      (3/(X.value s:ℝ)) y := by
  have sub : u ⊆ s := fun _ hi => (mem_filter.mp (mem_filter.mp (h.subset hi)).1).1
  have pos : 0 ≤ 3/(X.value s:ℝ) := div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)
  refine ⟨row_flush X k s y hy,disjoint_input X k s y,h.subset.trans (small_sub X k s),
    hy.restrict sub,fun i hi _ hj => row_separation X k s y hy (sub hi) (h.inside i hi) hj,
    pos,?_,medium_upper X k s y hp hn,?_,?_,h.marked,h.opposite,h.short,h.spread⟩
  · rw [div_mul_eq_mul_div]
    linarith only [hm]
  · rw [small_eq X k s hp]
    linarith only [h.loss]
  · rw [small_eq X k s hp]
    exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (X.value_mono h.subset)) pos

theorem low_tall {u : Finset ι} (hp : 0 < X.value s) (hy : X.Fits s y)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (hm : ((classes X k s).mass hp).M - 6*b ≤ 3*(X.value (pushed X k s y).tasks:ℝ)/X.value s)
    (h : Remaining X k s y u) {m : ℕ} (T : Cells.Schedule X m) :
    let a := pick T (pushed X k s y) (smallInput X k)
    X.Valid a ∧ (2+b)*(X.value s:ℝ) < 3*(X.value a.tasks:ℝ) := by
  have g := survivors X k s y hp hy hn hm h
  have hg := g.gain T hn hh
  rw [div_mul_eq_mul_div] at hg
  exact ⟨pick_valid T g.flush g.disjoint,(lt_div_iff₀ (Rat.cast_pos.mpr hp)).mp hg⟩

end SAP.Quantitative.Cutoff
