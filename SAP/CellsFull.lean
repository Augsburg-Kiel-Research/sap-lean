/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinySize

@[expose] public section

/-! Full-height tasks improve the first score by their entire profit.
Use the second solver on the comparison retaining only full-height tall
tasks. All small tasks then avoid every retained tall task. The actual
algorithm still receives the original input. -/
namespace SAP.Quantitative.Cutoff
open Tiny.Layer Finset

variable {ι : Type} (P : Classes ι) [DecidableEq ι]

def reduced : Classes ι := { P with s := P.rest ∪ zeroMarks P }

theorem reduced_sub : (reduced P).s ⊆ P.s :=
  union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))

theorem reduced_tall : (reduced P).H = zeroMarks P := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact (mem_union.mp h).resolve_left fun e => (mem_filter.mp e).2 h'
  · intro h
    exact mem_filter.mpr ⟨mem_union_right _ h,(mem_filter.mp (mem_filter.mp h).1).2⟩

theorem reduced_rest : (reduced P).rest = P.rest := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact (mem_union.mp h).resolve_right fun e => h' (mem_filter.mp (mem_filter.mp e).1).2
  · exact fun h => mem_filter.mpr ⟨mem_union_left _ h,(mem_filter.mp h).2⟩

theorem reduced_far {y : ι → ℝ} (hy : P.X.Fits P.s y) : (reduced P).I = P.small := by
  have he : (reduced P).small = P.small := by rw [Classes.small,reduced_rest]; rfl
  rw [Classes.I,he]
  apply filter_true_of_mem
  intro i hi h
  obtain ⟨j,hj⟩ := h
  obtain ⟨hj,hm⟩ := mem_filter.mp hj
  rw [reduced_tall] at hj
  obtain ⟨ht,hz⟩ := mem_filter.mp hj
  have h := hy.pair (Classes.mem_rest (mem_filter.mp hi).1).1
    (Classes.mem_tall ht).1 (Classes.distinct (mem_filter.mp hi).1 ht) hm
  exact hz (lt_of_lt_of_le (P.X.pos i) (le_sub_iff_add_le.mpr h))

theorem reduced_score {y : ι → ℝ} (hy : P.X.Fits P.s y) :
    P.rowA + P.X.value (zeroMarks P) ≤ (reduced P).rowB := by
  have he : (reduced P).M = P.M := by rw [Classes.M,reduced_rest]; rfl
  rw [Classes.rowA,Classes.rowB,reduced_tall,he,reduced_far P hy]
  change _ ≤ P.X.value (zeroMarks P) + P.X.value P.M/2 + P.X.value P.small +
    P.X.value (reduced P).S
  linarith only [P.X.value_nonneg (reduced P).S]

omit [DecidableEq ι] in
theorem full_le : P.rowA + P.X.value (zeroMarks P) ≤ P.X.value P.s := by
  have h : P.X.value (zeroMarks P) ≤ P.X.value P.H := P.X.value_mono (filter_subset _ _)
  unfold Classes.rowA
  linarith only [P.tall_rest,P.med_small,h,P.X.value_nonneg P.M]

noncomputable def full := 3 * (P.X.value (zeroMarks P):ℝ) / P.X.value P.s

variable [Fintype ι] (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s)

include h hs in
theorem full_score (hp : 0 < X.value s) :
    let Q := classes X k s
    Covers X s (secondOutputs X k ids hn all) ((Q.mass hp).A + full Q) := by
  obtain ⟨y,hy⟩ := hs
  let Q := classes X k s
  have sub : (reduced Q).s ⊆ s := reduced_sub Q
  obtain ⟨b,hb,hv⟩ := second_solve X k ids hn all (reduced Q).s
    (fun i hi => h i (sub hi)) ⟨y,hy.restrict sub⟩
  have he : (1-6*e)*(Q.rowA + X.value (zeroMarks Q)) ≤ X.value b.tasks :=
    (mul_le_mul_of_nonneg_left (reduced_score Q hy) (by norm_num [e,n] : 0 ≤ 1-6*e)).trans hv
  have he' : (1-6*f)*((Q.rowA:ℝ) + X.value (zeroMarks Q)) ≤ X.value b.tasks := by
    rw [← cast_e]
    exact_mod_cast he
  have hl : (Q.rowA:ℝ) + X.value (zeroMarks Q) ≤ X.value s := by exact_mod_cast full_le Q
  have hf : (0:ℝ) ≤ f := by norm_num [f]
  have hs' : (0:ℝ) < X.value s := Rat.cast_pos.mpr hp
  refine ⟨b,hb,?_⟩
  change (((Q.mass hp).A + 3 * (X.value (zeroMarks Q):ℝ) / X.value s) - 2^16*f)*
    (X.value s:ℝ) ≤ 3*(X.value b.tasks:ℝ)
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hs'.ne']
  have hv' : (Q.mass hp).A * (X.value s:ℝ) = 3*(Q.rowA:ℝ) := score_eq X k s hp
  linarith only [he',hv',mul_le_mul_of_nonneg_left hl hf,mul_nonneg hf hs'.le]

include h hs in
theorem full_bound (hp : 0 < X.value s) (hnr : ((classes X k s).mass hp).Near)
    (low : ∀ t, Covers X s (secondOutputs X k ids hn all) t → t ≤ 2+b) :
    full (classes X k s) ≤ 3*b := by
  have hv := low _ (full_score X k ids hn all s h hs hp)
  linarith only [hv,hnr.a_low]

end SAP.Quantitative.Cutoff
