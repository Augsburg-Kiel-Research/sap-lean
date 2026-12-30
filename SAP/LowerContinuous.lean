/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerScore

@[expose] public section

/-! # Continuity of finite integrals in their parameters -/

namespace SAP.Lower.Primitive
open Set Filter Topology
noncomputable section

theorem unit_continuous (F : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun u => unit (F u)) := by
  have hc : ∀ u, Continuous (F u) := fun u => hf.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := x-1) (b := x+1) |>.prod (isCompact_Icc (a := 0) (b := 1)))
      |>.uniformContinuousOn_of_continuous hf.continuousOn)
    (ε/2) (half_pos hε)
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,?_⟩
  intro y hy
  have hh : y ∈ Icc (x-1) (x+1) := by
    have := hy.trans_le (min_le_left _ _)
    rw [Real.dist_eq,abs_lt] at this
    constructor <;> linarith
  have hb : ∀ t ∈ Icc (0:ℝ) 1, -(ε/2) ≤ (F y-F x) t ∧ (F y-F x) t ≤ ε/2 := by
    intro t ht
    have h := he (y,t) ⟨hh,ht⟩ (x,t) ⟨⟨by linarith,by linarith⟩,ht⟩
      (by rw [Prod.dist_eq,dist_self,max_lt_iff]; exact ⟨hy.trans_le (min_le_right _ _),hδ⟩)
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨h.1.le,h.2.le⟩
  have ht := unit_bound ((hc y).sub (hc x)) hb
  rw [unit_sub (hc y) (hc x)] at ht
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem rescale {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    integral f x = unit (fun t => f (x*t)*x) := by
  have hc : Continuous (fun t => f (x*t)*x) :=
    (hf.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hh : ∀ t, HasDerivAt (fun u => integral f (x*u)) (f (x*t)*x) t := fun t =>
    ((derivative hf _).comp t ((hasDerivAt_id' t).const_mul x)).congr_deriv (by simp)
  rw [unit_eq hc _ hh,mul_one,mul_zero,zero hf,sub_zero]

theorem continuous_parameter (F : ℝ → ℝ → ℝ) (x : ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (hx : Continuous x) :
    Continuous fun u => integral (F u) (x u) := by
  have he : (fun u => integral (F u) (x u)) =
      (fun u => unit (fun t => F u (x u*t)*x u)) :=
    funext fun _ => rescale (hf.comp (continuous_const.prodMk continuous_id)) _
  rw [he]
  refine unit_continuous _ ?_
  exact (hf.comp (continuous_fst.prodMk ((hx.comp continuous_fst).mul continuous_snd))).mul
    (hx.comp continuous_fst)

end
end SAP.Lower.Primitive
