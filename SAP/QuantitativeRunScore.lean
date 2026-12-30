/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRuns

@[expose] public section

/-!
# Accounting for the constant-run trial

Together with the first-score outputs, a successful run trial already
gives the strict gain. Otherwise the entire no-mark loss fits its budget.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows
attribute [local irreducible] Runs.solve pick

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)
    {m : ℕ} (T : Cells.Schedule X m)

theorem constant_loss (hp : 0 < X.value s) (hy : X.Fits s y)
    (lower : 2-E ≤ 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ))
    (low : 3/(X.value s:ℝ)*
      (X.value (Runs.solve T (pushed X k s y) (smallInput X k)).tasks:ℝ) ≤ 2+b)
    (u : Finset ι) (hu : u ⊆ middleSmall X k s y)
    (hc : ∀ i ∈ u, ConstantPair X (pushed X k s y) i) :
    3/(X.value s:ℝ)*(X.value u:ℝ) ≤ 4*E := by
  have hs : u ⊆ (classes X k s).small := hu.trans (filter_subset _ _)
  have he : u ⊆ s := fun _ hi => (mem_filter.mp (mem_filter.mp (hs hi)).1).1
  have hv := Runs.solve_bound T (row_flush X k s y hy) (disjoint_input X k s y)
    (hs.trans (small_sub X k s)) (hy.restrict he)
    (fun i hi _ hj => row_separation X k s y hy (he hi) (mem_filter.mp (hu hi)).2 hj) hc
  have hsc : (0:ℝ) ≤ 3/(X.value s:ℝ) := div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)
  have hh := mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr hv) hsc
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hh
  have hb : 3*b ≤ E := by norm_num [b,E]
  linarith only [hh,low,lower,hb]

def both (rows : Answer ι) := X.better (Runs.solve T rows (smallInput X k))
  (pick T rows (smallInput X k))

theorem both_valid (hy : X.Fits s y) : X.Valid (both X k T (pushed X k s y)) := by
  have hr := row_flush X k s y hy
  have hd := disjoint_input X k s y
  rw [both,Instance.better]
  split
  · exact pick_valid T hr hd
  · exact (Runs.solve_spec T hr.valid hd).1

omit [LinearOrder ι] [Fintype ι] in
theorem better_gain (a c : Answer ι) (v : ℝ)
    (h : v < 3*(X.value a.tasks:ℝ) ∨ v < 3*(X.value c.tasks:ℝ)) :
    v < 3*(X.value (X.better a c).tasks:ℝ) := by
  rw [Instance.better]
  split
  next h' =>
    exact h.elim (fun h => h.trans_le
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr h') (by norm_num))) id
  next h' =>
    exact h.elim id fun h => h.trans_le
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (le_of_not_ge h')) (by norm_num))

omit [LinearOrder ι] [Fintype ι] in
theorem combine_gain (a c : Answer ι) (hp : 0 < X.value s)
    (h : 3/(X.value s:ℝ)*(X.value a.tasks:ℝ) ≤ 2+b →
      (2+b)*(X.value s:ℝ) < 3*(X.value c.tasks:ℝ)) :
    (2+b)*(X.value s:ℝ) < 3*(X.value (X.better a c).tasks:ℝ) := by
  apply better_gain
  rcases le_or_gt (3/(X.value s:ℝ)*(X.value a.tasks:ℝ)) (2+b) with hu|hu
  · exact Or.inr (h hu)
  · rw [div_mul_eq_mul_div] at hu
    exact Or.inl ((lt_div_iff₀ (Rat.cast_pos.mpr hp)).mp hu)

theorem both_gain (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (low : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b)
    (exterior : 3/(X.value s:ℝ) *
      ((X.value (classes X k s).small:ℝ) - X.value (middleSmall X k s y)) ≤ 4*E/oneSide)
    (weak : ∀ a u, a ∈ Long.menu X (pushed X k s y) (2^27-4) → u ⊆ (classes X k s).small →
      Bands.Offered X (pushed X k s y) a u →
      3/(X.value s:ℝ)*(X.value a.tasks:ℝ) + oneSide*(3/(X.value s:ℝ)*(X.value u:ℝ)) ≤ 2+E)
    (density : ∀ z, Bounded X (pushed X k s y) (smallInput X k) (middleSmall X k s y) z →
      ∃ u ⊆ z, Bands.Spread X (pushed X k s y) u ∧
        3/(X.value s:ℝ)*((X.value z:ℝ)-X.value u) ≤ densityBudget)
    (a c : Answer ι)
    (ha : a = (Runs.solve (Cells.Fixed.schedule X ids hi all) (pushed X k s y) (smallInput X k)))
    (hc : c = (pick (Cells.Fixed.schedule X ids hi all) (pushed X k s y) (smallInput X k))) :
    (2+b)*(X.value s:ℝ) < 3*(X.value (X.better a c).tasks:ℝ) := by
  apply combine_gain X s a c hp
  intro hu
  rw [ha] at hu
  have hl := (row_bounds X k s y h hy hp ids hi all hn hh low).2.2.1
  have g : Tests X k s y :=
    ⟨exterior,weak,constant_loss X k s y (Cells.Fixed.schedule X ids hi all) hp hy hl hu,density⟩
  rw [hc]
  exact (g.gain X k s y h hy hp ids hi all hn hh low).2

end SAP.Quantitative.Cutoff
