/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabReduce

@[expose] public section

/-!
# Short windows in a volume trial

Reserve the interval ending at the far limit and a further guard
of the same height. A greedy independent set on these doubled
intervals keeps at least an eighth of the original volume. Every
guard permits a strict negative query after the body, which rules
out duplicate names in the height-order table.
-/
namespace SAP.Quantitative.Trim.Narrow
open Finset Tiny SAP.Quantitative.Trim.Matrix
variable {ι σ W : Type} [LinearOrder ι]
    (X : Instance ι) (R : ι → ℚ) (i j : ι)

def separate := R i + X.height i ≤ R j - X.height j ∨ R j + X.height j ≤ R i - X.height i

instance : Decidable (separate X R i j) := by unfold separate; infer_instance

variable {X R i j} {D : Survey σ W} {test : Test ι σ} {roof : ℚ} {n : ℤ}
    {a b : σ} {x : W} {L : ι → ℚ} {s v : Finset ι} {y : ι → ℝ}

omit [LinearOrder ι] in
set_option exponentiation.threshold 320 in
theorem tiny (h : Comparison D X test roof n a b x L R s y) (hi : i ∈ s) :
    10 * X.height i < pow2 n := by
  have hh : 2^300 * X.height i < R i := lt_of_not_ge (h.small i hi)
  have he := (h.reaches i hi).2.1
  rw [Tiny.succ] at he
  have hn : (20:ℚ) ≤ 2^300 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right hn (X.pos i).le,hh,he]

omit [LinearOrder ι] in
theorem body (h : Comparison D X test roof n a b x L R s y) (hi : i ∈ s)
    (hw : R i - max (low n) (L i) ≤ 4 * X.height i) :
    low n ≤ R i - X.height i ∧ R i - 4*X.height i ≤ L i ∧ L i ≤ R i - X.height i := by
  have hh := tiny h hi
  have hr := (h.reaches i hi).1
  have he : low n < R i - 4*X.height i := by
    unfold low; linarith only [hh,hr,X.pos i]
  rw [sub_le_comm,le_max_iff] at hw
  obtain ⟨hl,hu⟩ := h.original.range _ hi
  refine ⟨by linarith only [he,X.pos i],hw.resolve_left he.not_ge,?_⟩
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [Rat.cast_sub]
  linarith only [hl,hu]

omit [LinearOrder ι] in
theorem charge (h : Comparison D X test roof n a b x L R s y)
    (hv : v ⊆ s) (hw : ∀ i ∈ v, R i - max (low n) (L i) ≤ 4 * X.height i)
    (hh : ∀ i ∈ v, X.height i ≤ X.height j)
    (hc : ∀ i ∈ v, ¬separate X R i j) :
    v.sum X.height ≤ 8*X.height j := by
  obtain ⟨t,ht⟩ := h.active
  have bound (i : ι) (hi : i ∈ v) :
      ((R j-6*X.height j:ℚ):ℝ) ≤ y i ∧
        y i + X.height i ≤ ((R j-6*X.height j:ℚ):ℝ) + ((8*X.height j:ℚ):ℝ) := by
    have hl := (body h (hv hi) (hw _ hi)).2.1
    have h₁ := lt_of_not_ge (fun he => hc i hi (Or.inl he))
    have h₂ := lt_of_not_ge (fun he => hc i hi (Or.inr he))
    have hb : R j - 6*X.height j ≤ L i := by linarith only [hl,h₁,hh _ hi]
    have hu : R i ≤ R j - 6*X.height j + 8*X.height j := by linarith only [h₂,hh _ hi]
    exact ⟨(Rat.cast_le.mpr hb).trans (h.original.range _ (hv hi)).1,
      (h.original.range _ (hv hi)).2.trans (by rw [← Rat.cast_add]; exact Rat.cast_le.mpr hu)⟩
  exact slot_volume (bottom := ((R j-6*X.height j:ℚ):ℝ)) h.original.fits hv
    (fun i hi => ht _ (hv hi)) (mul_nonneg (by norm_num) (X.pos j).le)
    (fun i hi => (bound i hi).1) (fun i hi => (bound i hi).2)

theorem sparse (h : Comparison D X test roof n a b x L R s y)
    (hv : v ⊆ s) (hw : ∀ i ∈ v, R i - max (low n) (L i) ≤ 4 * X.height i) :
    ∃ u ⊆ v, (∀ i ∈ u, ∀ j ∈ u, i ≠ j → separate X R i j) ∧
      v.sum X.height ≤ 8*u.sum X.height := by
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases hn : v.Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image v X.height hn
      let w := v.filter (fun i => separate X R i j)
      have hs : w ⊆ v := filter_subset _ _
      have hne : j ∉ w := by
        intro he
        have hh := (mem_filter.mp he).2
        rcases hh with hh|hh <;> linarith only [hh,X.pos j]
      obtain ⟨u,hu,he,hp⟩ := ih w ⟨hs,fun h => hne (h hj)⟩ (hs.trans hv)
        (fun i hi => hw i (hs hi))
      refine ⟨insert j u,insert_subset hj (hu.trans hs),?_,?_⟩
      · intro i hi k hk ne
        rcases mem_insert.mp hi with rfl|hii <;> rcases mem_insert.mp hk with rfl|hkk
        · exact (ne rfl).elim
        · exact (mem_filter.mp (hu hkk)).2.symm
        · exact (mem_filter.mp (hu hii)).2
        · exact he _ hii _ hkk ne
      · have hh := charge (j := j) h ((sdiff_subset (t := w)).trans hv)
          (fun i hi => hw _ (mem_sdiff.mp hi).1) (fun i hi => hmax _ (mem_sdiff.mp hi).1)
          (fun i hi he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩))
        rw [sum_insert (fun h => hne (hu h)),← sum_sdiff hs]
        linarith only [hh,hp]
    · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp hn]⟩

end SAP.Quantitative.Trim.Narrow
