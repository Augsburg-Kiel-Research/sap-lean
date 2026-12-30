/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerLeibniz

@[expose] public section

/-! # Differentiating primitives with moving endpoints -/

namespace SAP.Lower.Primitive
open Set Filter Topology
noncomputable section
theorem shift (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    integral f b = integral f a + (b-a)*unit (fun t => f (a+(b-a)*t)) := by
  let D := fun t => f (a+(b-a)*t)
  have hc : Continuous D := hf.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hd : ∀ t, HasDerivAt (fun u => integral f (a+(b-a)*u) - (b-a)*integral D u) 0 t := by
    intro t
    refine (((derivative hf _).comp t (((hasDerivAt_id' t).const_mul (b-a)).const_add a)).fun_sub
      ((derivative hc t).const_mul (b-a))).congr_deriv ?_
    unfold D
    ring
  obtain ⟨_,_,hh⟩ := slope_value _ _ zero_lt_one (fun t _ => hd t)
  simp only [slope_def_field,mul_one,mul_zero,add_zero,sub_zero,div_one,zero hc] at hh
  rw [show a+(b-a) = b by ring] at hh
  change _ = _ + _ * integral D 1
  linarith

theorem mul_zero_at {f g : ℝ → ℝ} {a x : ℝ} (hf : HasDerivAt f a x) (hz : f x = 0)
    (hg : ContinuousAt g x) : HasDerivAt (fun t => f t*g t) (a*g x) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine (hf.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards with y
  simp only [slope_def_field,hz,zero_mul,sub_zero]
  ring

theorem moving {F : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {a' x : ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (ha : Continuous a)
    (hd : HasDerivAt a a' x) :
    HasDerivAt (fun t => integral (F t) (a t) - integral (F t) (a x))
      (a'*F x (a x)) x := by
  let E := fun t u => F t (a x + (a t-a x)*u)
  have he : Continuous (fun p : ℝ × ℝ => E p.1 p.2) :=
    hf.comp (continuous_fst.prodMk (continuous_const.add
      (((ha.comp continuous_fst).sub continuous_const).mul continuous_snd)))
  have hb : unit (E x) = F x (a x) := by
    have hc : Continuous (E x) := he.comp (continuous_const.prodMk continuous_id)
    rw [unit_eq hc (fun u => u*F x (a x)) (by
      intro t
      exact ((hasDerivAt_id' t).mul_const _).congr_deriv (by simp [E]))]
    ring
  rw [← hb]
  refine (mul_zero_at (hd.sub_const (a x)) (sub_self _) (unit_continuous E he).continuousAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [shift (F y) (hf.comp (continuous_const.prodMk continuous_id)) (a x) (a y),add_sub_cancel_left]

theorem fixed {F D : ℝ → ℝ → ℝ} {x r : ℝ} (hr : 0 ≤ r)
    (hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hc : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (hd : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 r, HasDerivAt (fun v => F v t) (D y t) y) :
    HasDerivAt (fun y => integral (F y) r) (integral (D x) r) x := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hd
  let f := fun y t => F y (r*t)*r
  let d := fun y t => D y (r*t)*r
  have hfc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) :=
    (hf.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))).mul continuous_const
  have hdc : Continuous (fun p : ℝ × ℝ => d p.1 p.2) :=
    (hc.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))).mul continuous_const
  have he : (fun y => integral (F y) r) = fun y => unit (f y) :=
    funext fun y => rescale (hf.comp (continuous_const.prodMk continuous_id)) r
  rw [he,rescale (f := D x) (hc.comp (continuous_const.prodMk continuous_id)) r]
  refine unit_deriv f d x (half_pos hδ)
    (fun _ _ => hfc.comp (continuous_const.prodMk continuous_id)) ?_
    (hdc.comp (continuous_const.prodMk continuous_id)) hdc.continuousOn
  intro y hy t ht
  exact (hb (y := y) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hy.1,hy.2])
    (r*t) ⟨mul_nonneg hr ht.1,mul_le_of_le_one_right hr ht.2⟩).mul_const r

end
end SAP.Lower.Primitive
