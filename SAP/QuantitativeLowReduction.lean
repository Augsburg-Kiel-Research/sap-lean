/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativePrune

@[expose] public section

/-!
# Reduction of the low-tall comparison to the initial deletions

After the first score, the geometric bounds used here concern the
exterior, one-sided trials, constant pairs and density trimming. The
first moment and leaf-profit conclusions are derived by the algorithm
on the original flush rows.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)

noncomputable def middleSmall := (classes X k s).small.filter (Interior X y (edgeWidth X k))

structure Tests : Prop where
  exterior : 3/(X.value s:ℝ) *
    ((X.value (classes X k s).small:ℝ) - X.value (middleSmall X k s y)) ≤ 4*E/oneSide
  oneSided : ∀ a u, a ∈ Long.menu X (pushed X k s y) (2^27-4) → u ⊆ (classes X k s).small →
    Bands.Offered X (pushed X k s y) a u →
    3/(X.value s:ℝ)*(X.value a.tasks:ℝ) + oneSide*(3/(X.value s:ℝ)*(X.value u:ℝ)) ≤ 2+E
  constant : ∀ u ⊆ middleSmall X k s y, (∀ i ∈ u, ConstantPair X (pushed X k s y) i) →
    3/(X.value s:ℝ)*(X.value u:ℝ) ≤ 4*E
  density : ∀ z, Bounded X (pushed X k s y) (smallInput X k) (middleSmall X k s y) z →
    ∃ u ⊆ z, Bands.Spread X (pushed X k s y) u ∧
      3/(X.value s:ℝ)*((X.value z:ℝ)-X.value u) ≤ densityBudget

theorem Tests.remaining (g : Tests X k s y)
    (hy : X.Fits s y) (hp : 0 < X.value s)
    (lower : 2-E ≤ 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ))
    (upper : 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ) ≤ 2+E) :
    ∃ u, Remaining X k s y u := by
  have h : Low X (pushed X k s y) (classes X k s).small (3/(X.value s:ℝ)) :=
    ⟨row_flush X k s y hy,(disjoint_input X k s y).mono_right (small_sub X k s),
      small_load X k s y hy,div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le),
      lower,upper,g.oneSided⟩
  have hs : middleSmall X k s y ⊆ (classes X k s).small := filter_subset _ _
  obtain ⟨z,hz,hp'⟩ := h.prune hs (hs.trans (small_sub X k s)) g.constant
  obtain ⟨u,hu,hw,hd⟩ := g.density z hz
  have hm := hu.trans hz.subset
  refine ⟨u,hm.trans hs,fun _ hi => (mem_filter.mp (hm hi)).2,?_,
    fun i hi => hz.marked i (hu hi),fun i hi => hz.opposite i (hu hi),
    fun i hi => hz.short i (hu hi),hw⟩
  rw [← total_budget]
  unfold pruningBudget
  linarith only [g.exterior,hp',hd]

theorem Tests.gain (g : Tests X k s y) (h : Retained X k s)
    (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (low : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b) :
    let T := Cells.Fixed.schedule X ids hi all
    let a := pick T (pushed X k s y) (smallInput X k)
    X.Valid a ∧ (2+b)*(X.value s:ℝ) < 3*(X.value a.tasks:ℝ) := by
  obtain ⟨_,hm,hl,hr⟩ := row_bounds X k s y h hy hp ids hi all hn hh low
  obtain ⟨u,hu⟩ := g.remaining X k s y hy hp hl hr
  rw [div_mul_eq_mul_div] at hm
  exact low_tall X k s y hp hy hn hh hm hu (Cells.Fixed.schedule X ids hi all)

end SAP.Quantitative.Cutoff
