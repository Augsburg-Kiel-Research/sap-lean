/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGBalance
public import SAP.LowerPath

@[expose] public section

/-! # The mixed derivative identity for Gaussian lower orthants -/

namespace SAP.Lower.Gaussian
open Set Filter Topology
noncomputable section

def Rule (n : ℕ) : Prop :=
  ∀ {S : Axes}, S.card = n → ∀ {x v : ℝ → Quad} {s : ℝ}, Path x v s →
    ∀ {u : ℝ → ℝ} {a : ℝ}, Continuous u → HasDerivAt u a s → Safe n (u s) →
    HasDerivAt (fun t => C n S (x t) (u t))
      (grad n S (x s) (v s) (u s) - a*flow n S (x s) (u s)) s

variable {n : ℕ} {S : Axes} {x v : ℝ → Quad} {s r : ℝ}

theorem derivative_two (ih : Rule n) (hs : S.card = n+2) (hp : Path x v s)
    (hr : Safe (n+2) r) (i : Idx) (hi : i ∈ S) (j : Idx) (hj : j ∈ S.erase i) :
    HasDerivAt (fun t => two (C n) S (x t) r i j)
      (cartesianPair n S (x s) (v s) r i j) s := by
  have hc : ((S.erase i).erase j).card = n := by
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi,hs]
    omega
  have hn : Safe n (step (step r)) := by
    cases n with
    | zero =>
      exact ⟨div_nonneg hr.next.1 (denom_pos _).le,by simp⟩
    | succ n => exact hr.next.next
  have he := hr.two (by omega)
  have hd := ih hc (hp.pair i j he) continuous_const (hasDerivAt_const s _) hn
  refine ((pair_deriv hp.atPoint i j he).fun_mul hd).congr_deriv ?_
  simp only [zero_mul,sub_zero]
  unfold cartesianPair W
  rw [two_swap (C n) S (x s) he j i]
  congr 1
  · rw [two]
    ring
  · unfold grad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vel₂,tri_eq]
    ring

theorem derivative_flux (ih : Rule n) (hs : S.card = n+2) (hp : Path x v s)
    (hr : Safe (n+2) r) :
    HasDerivAt (fun t => flux (C n) S (x t) r) (-mixed n S (x s) (v s) r) s := by
  rw [←balance hs (x s) (v s) hr]
  exact (HasDerivAt.fun_sum fun i hi => HasDerivAt.fun_sum fun j hj =>
    derivative_two ih hs hp hr i hi j hj).div_const 2

theorem derivative_radial (y w : Quad)
    (hr : Safe (n+2) r) (i : Idx) :
    w i * φ (y i) *
      (grad (n+1) (S.erase i) (cond i y r) (vel₁ i y r) (step r) -
        1/(1-r)^2 * flow (n+1) (S.erase i) (cond i y r) (step r)) =
      ∑ j ∈ S.erase i, radialPair n S y w r i j := by
  have he := hr.two (by omega)
  have hr' : 0 < 1-r := by linarith [he.half]
  have hσ := sigma_pos r
  have hid : (1+2*step r) / sigma r ^ 2 = 1/(1-r)^2 := by
    rw [step_eq he,sigma_sq he]
    have hb : 0 < 1-r^2 := by rw [←sigma_sq he];positivity
    field_simp
    ring
  unfold grad flow flux pairs radialPair
  rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [W,two,vel₁,pair,cond₂,Nat.add_sub_cancel]
    ring
  · rw [←hid,←Finset.mul_sum]
    simp only [tri,←Finset.mul_sum,show n+1-2 = n-1 by omega]
    ring

theorem derivative_grad (ih : Rule (n+1)) (hs : S.card = n+2) (y w : Quad)
    (hr : Safe (n+2) r) (hu : 0 < r) :
    HasDerivAt (grad (n+2) S y w) (mixed n S y w r) r := by
  have he := hr.two (by omega)
  unfold grad mixed pairs
  refine HasDerivAt.fun_sum fun i hi => ?_
  have hi' : (S.erase i).card = n+1 := by rw [Finset.card_erase_of_mem hi,hs];omega
  exact ((ih hi' (single_path i y he hu) step_cont (step_deriv he) hr.next).const_mul
    (w i*φ (y i))).congr_deriv (derivative_radial (S := S) y w hr i)

end
end SAP.Lower.Gaussian
