/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPrimitive

@[expose] public section

/-! # The fundamental theorem for the constructed primitives -/

namespace SAP.Lower.Primitive
open Set Filter Topology
noncomputable section

variable {f : ℝ → ℝ} {a b : ℝ}

theorem secant (hf : Continuous f) (h : a < b) {m M : ℝ}
    (hl : ∀ t ∈ Icc a b, m ≤ f t) (hu : ∀ t ∈ Icc a b, f t ≤ M) :
    m ≤ _root_.slope (integral f) a b ∧ _root_.slope (integral f) a b ≤ M := by
  rw [slope_def_field,difference hf h.le,le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
  exact ⟨le_csSup (bounded hf h.le) (lower_mem m hl),
    csSup_le (nonempty hf _ _) (fun _ hz => upper h.le M hu hz)⟩

theorem derivative (hf : Continuous f) (x : ℝ) : HasDerivAt (integral f) (f x) x := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2)
    (half_pos hε)
  have he : ∀ᶠ y in 𝓝[≠] x, dist y x < δ :=
    (Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun _ h => h⟩).filter_mono nhdsWithin_le_nhds
  filter_upwards [he,eventually_mem_nhdsWithin] with y hy hn
  have hn' : y ≠ x := hn
  have hl : ∀ t, dist t x < δ → f x - ε/2 ≤ f t ∧ f t ≤ f x + ε/2 := by
    intro t ht
    have := hh ht
    rw [Real.dist_eq,abs_lt] at this
    constructor <;> linarith
  rw [Real.dist_eq,abs_lt] at hy ⊢
  rcases hn'.lt_or_gt with h|h
  · have hb : ∀ t ∈ Icc y x, f x - ε/2 ≤ f t ∧ f t ≤ f x + ε/2 := by
      intro t ht
      apply hl
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [ht.1,ht.2]
    have hs := secant hf h (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2)
    rw [slope_comm]
    constructor <;> linarith
  · have hb : ∀ t ∈ Icc x y, f x - ε/2 ≤ f t ∧ f t ≤ f x + ε/2 := by
      intro t ht
      apply hl
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [ht.1,ht.2]
    have hs := secant hf h (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2)
    constructor <;> linarith

theorem unique (hf : Continuous f) (g : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (f x) x)
    (x : ℝ) : integral f x = g x - g 0 := by
  let d := fun t => integral f t - g t
  have he : ∀ t, HasDerivAt d 0 t := fun t =>
    ((derivative hf t).sub (hg t)).congr_deriv (sub_self _)
  have hconst : ∀ a b, a < b → d a = d b := by
    intro a b hab
    obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope d (fun _ => 0) hab
      (fun z _ => (he z).continuousAt.continuousWithinAt) (fun z _ => he z)
    linarith [(eq_div_iff (sub_pos.mpr hab).ne').mp hs]
  have hh : d x = d 0 := by
    rcases lt_trichotomy x 0 with h|h|h
    · exact hconst _ _ h
    · rw [h]
    · exact (hconst _ _ h).symm
  unfold d at hh
  rw [zero hf] at hh
  linarith

end
end SAP.Lower.Primitive
