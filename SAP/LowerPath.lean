/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGOrthant

@[expose] public section

/-! # Differentiable paths and the first two conditional densities -/

namespace SAP.Lower.Gaussian
open Set Filter Topology
noncomputable section

def DPath (x : ℝ → Quad) (v : Quad) (s : ℝ) :=
  ∀ i, HasDerivAt (fun t => x t i) (v i) s

structure Path (x v : ℝ → Quad) (s : ℝ) : Prop where
  position : Continuous x
  velocity : Continuous v
  deriv : ∀ᶠ t in 𝓝 s, DPath x (v t) t

variable {x v : ℝ → Quad} {s : ℝ}

theorem Path.atPoint (h : Path x v s) : DPath x (v s) s := h.deriv.self_of_nhds

theorem Path.near (h : Path x v s) : ∀ᶠ t in 𝓝 s, Path x v t := by
  filter_upwards [eventually_eventually_nhds.mpr h.deriv] with t ht
  exact ⟨h.position,h.velocity,ht⟩

theorem prod_rule (S : Axes) (f : Idx → ℝ → ℝ) (g : Idx → ℝ)
    (h : ∀ i, HasDerivAt (f i) (g i) s) :
    HasDerivAt (fun t => ∏ i ∈ S, f i t)
      (∑ i ∈ S, g i * ∏ j ∈ S.erase i, f j s) s := by
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const s (1:ℝ))
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha,Finset.sum_insert ha,Finset.erase_insert ha]
    refine ((h a).fun_mul ih).congr_deriv ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : i ≠ a := by rintro rfl; contradiction
    rw [Finset.erase_insert_of_ne he.symm,Finset.prod_insert (by simp [ha])]
    ring

theorem product_deriv {v : Quad} (h : DPath x v s) (S : Axes) (n : ℕ) :
    HasDerivAt (fun t => product S (x t)) (grad n S (x s) v 0) s := by
  rw [grad_zero]
  exact prod_rule S (fun i t => Φ (x t i)) (fun i => v i * φ (x s i))
    (fun i => ((cdf_deriv _).comp s (h i)).congr_deriv (mul_comm _ _))

theorem pair_deriv {v : Quad} (h : DPath x v s) (i j : Idx) {r : ℝ} (hr : Safe 2 r) :
    HasDerivAt (fun t => pair i j (x t) r)
      (-((v i*(x s i+r*x s j)+v j*(x s j+r*x s i))/(sigma r)^2) * pair i j (x s) r) s := by
  have hp := sigma_pos r
  have hd : HasDerivAt (fun t => cond i (x t) r j) ((v j+r*v i)/sigma r) s :=
    ((h j).fun_add ((h i).const_mul r)).div_const _
  refine ((((phi_deriv _).comp s (h i)).fun_mul
    ((phi_deriv _).comp s hd)).div_const (sigma r)).congr_deriv ?_
  simp only [Function.comp_apply]
  unfold pair
  generalize φ (x s i) = a
  generalize φ (cond i (x s) r j) = b
  unfold cond
  field_simp
  linarith [congrArg (fun y => y * x s i * v i * a * b) (sigma_sq hr)]

def vel₂ (i j : Idx) (v : Quad) (r : ℝ) : Quad :=
  fun k => (v k + step r*(v i+v j))*factor r

theorem vel₂_cont (i j : Idx) : Continuous (fun p : Quad × ℝ => vel₂ i j p.1 p.2) := by
  have he : Continuous factor :=
    (sigma_cont.mul (sigma_cont.comp step_cont)).inv₀ (fun t =>
      (mul_pos (sigma_pos t) (sigma_pos (step t))).ne')
  exact continuous_pi fun k => (((continuous_apply k).comp continuous_fst).add
    ((step_cont.comp continuous_snd).mul (((continuous_apply i).comp continuous_fst).add
      ((continuous_apply j).comp continuous_fst)))).mul (he.comp continuous_snd)

theorem Path.pair (h : Path x v s) (i j : Idx) {r : ℝ} (hr : Safe 2 r) :
    Path (fun t => cond₂ i j (x t) r) (fun t => vel₂ i j (v t) r) s := by
  refine ⟨(cond₂_cont i j).comp (h.position.prodMk continuous_const),
    (vel₂_cont i j).comp (h.velocity.prodMk continuous_const),?_⟩
  filter_upwards [h.deriv] with u hu
  intro k
  simp only [cond₂_eq i j k _ hr,vel₂]
  exact ((hu k).fun_add (((hu i).fun_add (hu j)).const_mul _)).mul_const _

def vel₁ (i : Idx) (y : Quad) (r : ℝ) : Quad :=
  fun j => (y i + r*y j)/(sigma r)^3

theorem single_path (i : Idx) (y : Quad) {r : ℝ} (hr : Safe 2 r) (hp : 0 < r) :
    Path (cond i y) (vel₁ i y) r := by
  refine ⟨(cond_cont i).comp (continuous_const.prodMk continuous_id),
    continuous_pi fun j => (continuous_const.add (continuous_id.mul continuous_const)).div
      (sigma_cont.pow 3) (fun t => (pow_pos (sigma_pos t) 3).ne'),?_⟩
  filter_upwards [eventually_gt_nhds hp,eventually_lt_nhds hr.half] with u hu hu'
  intro j
  exact cond_r i j y ⟨hu.le,by norm_num;linarith⟩

end
end SAP.Lower.Gaussian
