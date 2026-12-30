/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerNormal

@[expose] public section

/-! # Differentiation of parameter-dependent primitives on a compact interval -/

namespace SAP.Lower.Primitive
open Set Filter Topology
noncomputable section

def unit (f : ℝ → ℝ) := integral f 1

variable {f g : ℝ → ℝ}

theorem unit_eq (hf : Continuous f) (g : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (f x) x) :
    unit f = g 1 - g 0 := unique hf g hg 1

theorem unit_sub (hf : Continuous f) (hg : Continuous g) :
    unit (f - g) = unit f - unit g := by
  rw [unit_eq (hf.sub hg) (fun t => integral f t - integral g t)
    (fun t => (derivative hf t).fun_sub (derivative hg t)),zero hf,zero hg,sub_self,sub_zero]
  rfl

theorem unit_div (hf : Continuous f) (c : ℝ) :
    (unit fun t => f t / c) = unit f / c := by
  rw [unit_eq (hf.div_const c) (fun t => integral f t / c)
    (fun t => (derivative hf t).div_const c),zero hf,zero_div,sub_zero]
  rfl

theorem unit_bound (hf : Continuous f) {m M : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t ∧ f t ≤ M) : m ≤ unit f ∧ unit f ≤ M := by
  simpa only [slope_def_field,sub_zero,zero hf,div_one,unit] using secant hf
    (show (0:ℝ) < 1 by norm_num) (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)

theorem slope_value (f g : ℝ → ℝ) {a b : ℝ} (h : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Icc a b, _root_.slope f a b = g t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨t,Ioo_subset_Icc_self ht,(slope_def_field _ _ _).trans he.symm⟩

theorem unit_deriv (F D : ℝ → ℝ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ u ∈ Icc (x-r) (x+r), Continuous (F u))
    (hd : ∀ u ∈ Icc (x-r) (x+r), ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun v => F v t) (D u t) u)
    (hc : Continuous (D x))
    (hu : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2)
      (Icc (x-r) (x+r) ×ˢ Icc (0:ℝ) 1)) :
    HasDerivAt (fun u => unit (F u)) (unit (D x)) x := by
  have hx : x ∈ Icc (x-r) (x+r) := ⟨by linarith,by linarith⟩
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hu)
    (ε/2) (half_pos hε)
  have he' : ∀ᶠ y in 𝓝[≠] x, dist y x < min r δ :=
    (Metric.eventually_nhds_iff.mpr ⟨_,lt_min hr hδ,fun _ h => h⟩).filter_mono nhdsWithin_le_nhds
  filter_upwards [he',eventually_mem_nhdsWithin] with y hy hn
  have hn' : y ≠ x := hn
  let P := fun t => _root_.slope (fun v => F v t) x y - D x t
  have hl : ∀ t ∈ Icc (0:ℝ) 1, -(ε/2) ≤ P t ∧ P t ≤ ε/2 := by
    intro t ht
    have hh : ∀ w ∈ Icc (min x y) (max x y),
        w ∈ Icc (x-r) (x+r) ∧ dist w x < δ := by
      intro w hw
      rw [Real.dist_eq,abs_lt] at hy
      rcases le_total x y with h|h
      · rw [min_eq_left h,max_eq_right h] at hw
        rw [Real.dist_eq,abs_lt]
        exact ⟨⟨by linarith [hw.1],by linarith [hw.2,min_le_left r δ]⟩,
          by constructor <;> linarith [hw.1,hw.2,min_le_right r δ]⟩
      · rw [min_eq_right h,max_eq_left h] at hw
        rw [Real.dist_eq,abs_lt]
        exact ⟨⟨by linarith [hw.1,min_le_left r δ],by linarith [hw.2]⟩,
          by constructor <;> linarith [hw.1,hw.2,min_le_right r δ]⟩
    obtain ⟨w,hw,hw'⟩ := slope_value (fun v => F v t) (fun v => D v t)
      (show min x y < max x y by rcases hn'.lt_or_gt with h|h <;> simp [h.le,h])
      (fun z hz => hd z (hh z hz).1 t ht)
    have h1 := he (w,t) ⟨(hh w hw).1,ht⟩ (x,t) ⟨hx,ht⟩ (by
      simp only [Prod.dist_eq,dist_self,max_lt_iff]; exact ⟨(hh w hw).2,hδ⟩)
    rw [Real.dist_eq,abs_lt] at h1
    unfold P
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h] at hw'
      rw [hw'];exact ⟨h1.1.le,h1.2.le⟩
    · rw [min_eq_right h,max_eq_left h] at hw'
      rw [slope_comm,hw'];exact ⟨h1.1.le,h1.2.le⟩
  have hy' : y ∈ Icc (x-r) (x+r) := by
    rw [Real.dist_eq,abs_lt] at hy
    constructor <;> linarith [min_le_left r δ]
  simp only [P,slope_def_field] at hl
  have hb := unit_bound (((hf y hy').sub (hf x hx)).div_const (y-x) |>.sub hc) hl
  have hfg := (hf y hy').sub (hf x hx)
  rw [unit_sub (hfg.div_const (y-x)) hc,unit_div hfg,unit_sub (hf y hy') (hf x hx)] at hb
  rw [slope_def_field,Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end SAP.Lower.Primitive
