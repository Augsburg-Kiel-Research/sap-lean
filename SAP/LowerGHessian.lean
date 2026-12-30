/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGExtension

@[expose] public section

/-! # The Hessian and its scaled row identities -/

namespace SAP.Lower.Gaussian
noncomputable section

def mass (x : Quad) (i j : Idx) := two (C 2) Finset.univ (scores x) (1/6) i j

def entry (x : Quad) (i j k : Idx) := mass x i j / (weights x i * weights x k)

def hessian (x : Quad) (i j : Idx) :=
  if i = j then (1/6) * ∑ k ∈ Finset.univ.erase i, entry x i k i else entry x i j j

theorem hessian_symm (x : Quad) (i j : Idx) : hessian x i j = hessian x j i := by
  by_cases h : i = j
  · rw [h]
  rw [hessian,hessian,ite_eq_right h,ite_eq_right (Ne.symm h),entry,entry,mass,mass,
    two_swap _ _ _ (safe_four.two (by decide)) i j,mul_comm (weights x i)]

theorem hessian_nonneg (x : Quad) (i j : Idx) (h : i ≠ j) : 0 ≤ hessian x i j := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  rw [hessian,ite_eq_right h,entry]
  exact div_nonneg
    (two_range (bounded 2) universe_card safe_four _ i (Finset.mem_univ _) j hj).1
    (mul_pos (weight_pos _ _) (weight_pos _ _)).le

theorem hessian_scaled (x : Quad) (i : Idx) :
    ∑ j, cov i j * hessian x i j * weights x j = 0 := by
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),cov,hessian,ite_eq_left rfl,ite_eq_left rfl,
    one_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h := (Finset.mem_erase.mp hj).1.symm
  have hi := weight_pos x i
  have hj' := weight_pos x j
  rw [hessian,cov,ite_eq_right h,ite_eq_right h,entry,entry]
  field_simp
  ring

theorem Path.cond {y w : ℝ → Quad} {s : ℝ} (p : Path y w s) (i : Idx) (r : ℝ) :
    Path (fun t => Gaussian.cond i (y t) r) (fun t => Gaussian.cond i (w t) r) s := by
  refine ⟨(cond_cont i).comp (p.position.prodMk continuous_const),
    (cond_cont i).comp (p.velocity.prodMk continuous_const),?_⟩
  filter_upwards [p.deriv] with t ht
  intro j
  exact ((ht j).fun_add ((ht i).const_mul r)).div_const _

def row (x v : Quad) (i : Idx) := ∑ j, hessian x i j * v j

theorem grad_condition (x v : Quad) (i : Idx) :
    grad 3 (Finset.univ.erase i) (cond i (scores x) (1/6))
      (cond i (speed x v) (1/6)) (1/5) = row x v i := by
  unfold row
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hessian,ite_eq_left rfl,
    Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_erase.mp hj).1.symm
  rw [hessian,ite_eq_right h,entry,entry]
  have hi := phi_pos (scores x i)
  have hj' := phi_pos (scores x j)
  have hσ := sigma_pos (1/6)
  simp only [mass,two,pair,weights,cond₂,step_sixth]
  change ((v j / φ (scores x j) + 1/6*(v i/φ (scores x i))) / sigma (1/6)) * _ * _ = _
  field_simp
  ring

theorem gradient_deriv (x v : Quad) (s : ℝ) (hi : inside (along x v s)) (i : Idx) :
    HasDerivAt (fun t => gradient (along x v t) i) (row (along x v s) v i) s := by
  obtain ⟨y,w,hp,hy,hw⟩ := score_path x v s hi
  refine HasDerivAt.congr_of_eventuallyEq
    ((fixed_rule (erase_card i) (hp.cond i (1/6)) safe_three).congr_deriv ?_) ?_
  · rw [hy.eq_of_nhds,hw]
    exact grad_condition _ _ _
  · filter_upwards [hy] with t ht
    rw [ht]
    rfl

theorem joint_second (x v : Quad) (s : ℝ) (hi : inside (along x v s)) :
    HasDerivAt (firstOrder gradient x v) (secondOrder hessian x v s) s := by
  unfold firstOrder secondOrder
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine ((gradient_deriv x v s hi i).mul_const (v i)).congr_deriv ?_
  rw [row,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end
end SAP.Lower.Gaussian
