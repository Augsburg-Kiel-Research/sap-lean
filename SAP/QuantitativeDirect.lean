/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLongBlocks

@[expose] public section

/-!
# Low tall profit when the two rows are supplied

The 29-scale trial and the constant-run trial give a strict gain after
only the weak one-sided and exterior comparisons. This variant needs
the original rows throughout each block. It avoids any density or
leaf-deletion hypothesis.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows
attribute [local irreducible] fullTrial Runs.solve

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)

def direct {m : ℕ} (T : Cells.Schedule X m) (rows : Answer ι) :=
  X.better (Runs.solve T rows (smallInput X k)) (fullTrial 29 X rows (smallInput X k))

theorem direct_valid {m : ℕ} (T : Cells.Schedule X m) (hy : X.Fits s y) :
    X.Valid (direct X k T (pushed X k s y)) := by
  have hr := row_flush X k s y hy
  have hd := disjoint_input X k s y
  rw [direct,Instance.better]
  split
  · exact fullTrial_valid _ hr hd
  · exact (Runs.solve_spec T hr.valid hd).1

omit [Fintype ι] [LinearOrder ι] in
theorem small_lower (hp : 0 < X.value s) (hn : ((classes X k s).mass hp).Near) :
    1-E ≤ 3/(X.value s:ℝ)*(X.value (classes X k s).small:ℝ) := by
  rw [← small_eq X k s hp]
  let q := (classes X k s).mass hp
  have he : 4*b ≤ E := by norm_num [b,E]
  linarith only [hn.medium.2,he,q.nonneg,q.total]

theorem direct_progress {m : ℕ} (T : Cells.Schedule X m)
    (hy : X.Fits s y) (hp : 0 < X.value s) (hn : ((classes X k s).mass hp).Near)
    (h : Low X (pushed X k s y) (classes X k s).small (3/(X.value s:ℝ)))
    (exterior : 3/(X.value s:ℝ) *
      ((X.value (classes X k s).small:ℝ)-X.value (middleSmall X k s y)) ≤ 4*E/oneSide)
    (low : 3/(X.value s:ℝ)*
      (X.value (Runs.solve T (pushed X k s y) (smallInput X k)).tasks:ℝ) ≤ 2+b) :
    (2+b)*(X.value s:ℝ) <
      3*(X.value (fullTrial 29 X (pushed X k s y) (smallInput X k)).tasks:ℝ) := by
  have sub : middleSmall X k s y ⊆ (classes X k s).small := filter_subset _ _
  have sub' : middleSmall X k s y ⊆ s :=
    fun _ hi => (mem_filter.mp (mem_filter.mp (sub hi)).1).1
  have hu := sub.trans (small_sub X k s)
  obtain ⟨z,hz,hp'⟩ := h.prune sub hu (constant_loss X k s y T hp hy h.lower low)
  have he := fullTrial_bound (n := 29) le_rfl h.flush (disjoint_input X k s y) hu hz
    (hy.restrict sub') (fun i hi _ hj =>
      row_separation X k s y hy (sub' hi) (mem_filter.mp hi).2 hj)
  have hv := mul_le_mul_of_nonneg_left he h.nonneg
  have hv' : 98/100 ≤ 3/(X.value s:ℝ)*(X.value z:ℝ) := by
    have hg := small_lower X k s hp hn
    norm_num [E,oneSide,spinePeriod] at exterior hp' hg
    linarith only [exterior,hp',hg]
  apply (lt_div_iff₀ (Rat.cast_pos (K := ℝ) |>.mpr hp)).mp
  rw [← div_mul_eq_mul_div]
  have hb : b+E < (98/100)/232 := by norm_num [b,E]
  linarith only [h.lower,hv',hv,hb]

theorem direct_gain {m : ℕ} (T : Cells.Schedule X m)
    (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (low : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b)
    (exterior : 3/(X.value s:ℝ) *
      ((X.value (classes X k s).small:ℝ)-X.value (middleSmall X k s y)) ≤ 4*E/oneSide)
    (weak : ∀ a u, a ∈ Long.menu X (pushed X k s y) (2^27-4) → u ⊆ (classes X k s).small →
      Bands.Offered X (pushed X k s y) a u →
      3/(X.value s:ℝ)*(X.value a.tasks:ℝ) + oneSide*(3/(X.value s:ℝ)*(X.value u:ℝ)) ≤ 2+E) :
    (2+b)*(X.value s:ℝ) < 3*(X.value (direct X k T (pushed X k s y)).tasks:ℝ) := by
  obtain ⟨hr,_,hl,hu⟩ := row_bounds X k s y h hy hp ids hi all hn hh low
  have h' : Low X (pushed X k s y) (classes X k s).small (3/(X.value s:ℝ)) :=
    ⟨hr,(disjoint_input X k s y).mono_right (small_sub X k s),small_load X k s y hy,
      div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le),hl,hu,weak⟩
  rw [direct]
  exact combine_gain X s _ _ hp (direct_progress X k s y T hy hp hn h' exterior)

end SAP.Quantitative.Cutoff
