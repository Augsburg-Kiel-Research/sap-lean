/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerContinuous

@[expose] public section

/-! # Parametric primitives with moving endpoints -/

namespace SAP.Lower.Primitive
open Set Filter Topology
noncomputable section

theorem on_segment {f g : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : 0 ≤ x)
    (hc : Continuous g) (hg : ∀ t ∈ Ioo 0 x, HasDerivAt g (f t) t) :
    integral f x = g x - g 0 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero hf,sub_self]
  let d := fun t => integral f t - g t
  have he : ∀ t ∈ Ioo 0 x, HasDerivAt d 0 t := fun t ht =>
    ((derivative hf t).sub (hg t ht)).congr_deriv (sub_self _)
  have hd : Continuous d := (continuous_iff_continuousAt.mpr fun t =>
    (derivative hf t).continuousAt).sub hc
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope d (fun _ => 0) h hd.continuousOn he
  have hh := (eq_div_iff (sub_pos.mpr h).ne').mp hs
  unfold d at hh
  rw [zero hf] at hh
  linarith

theorem unit_param {X : Type} [MetricSpace X] [ProperSpace X] (F : X → ℝ → ℝ)
    (hf : Continuous (fun p : X × ℝ => F p.1 p.2)) :
    Continuous (fun u => unit (F u)) := by
  have hc : ∀ u, Continuous (F u) := fun u => hf.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall x 1 |>.prod (isCompact_Icc (a := 0) (b := 1)))
      |>.uniformContinuousOn_of_continuous hf.continuousOn)
    (ε/2) (half_pos hε)
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,?_⟩
  intro y hy
  have hh : y ∈ Metric.closedBall x 1 := hy.le.trans (min_le_left _ _)
  have hb : ∀ t ∈ Icc (0:ℝ) 1, -(ε/2) ≤ (F y-F x) t ∧ (F y-F x) t ≤ ε/2 := by
    intro t ht
    have h := he (y,t) ⟨hh,ht⟩ (x,t) ⟨Metric.mem_closedBall_self zero_le_one,ht⟩
      (by rw [Prod.dist_eq,dist_self,max_lt_iff]; exact ⟨hy.trans_le (min_le_right _ _),hδ⟩)
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨h.1.le,h.2.le⟩
  have ht := unit_bound ((hc y).sub (hc x)) hb
  rw [unit_sub (hc y) (hc x)] at ht
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem param {X : Type} [MetricSpace X] [ProperSpace X] (F : X → ℝ → ℝ) (x : X → ℝ)
    (hf : Continuous (fun p : X × ℝ => F p.1 p.2)) (hx : Continuous x) :
    Continuous fun u => integral (F u) (x u) := by
  have he : (fun u => integral (F u) (x u)) =
      (fun u => unit (fun t => F u (x u*t)*x u)) :=
    funext fun _ => rescale (hf.comp (continuous_const.prodMk continuous_id)) _
  rw [he]
  refine unit_param _ ?_
  exact (hf.comp (continuous_fst.prodMk ((hx.comp continuous_fst).mul continuous_snd))).mul
    (hx.comp continuous_fst)

end
end SAP.Lower.Primitive
