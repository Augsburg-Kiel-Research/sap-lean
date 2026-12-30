/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerRadialValues

@[expose] public section

/-! # Conditioning a negative equicorrelation matrix

The positive continuations of the square root and denominator are only
used to state global continuity lemmas. Along every active integration
interval the ordinary formulas apply.
-/

namespace SAP.Lower.Gaussian
open Set Filter Topology
noncomputable section

abbrev Idx := Fin 4
abbrev Axes := Finset Idx

def Safe (n : ℕ) (r : ℝ) := 0 ≤ r ∧ n*r < 1
def sigma (r : ℝ) := √(max (1/8) (1-r^2))
def step (r : ℝ) := r / max (1/8) (1-r)
def cond (i : Idx) (x : Quad) (r : ℝ) : Quad :=
  fun j => (x j + r*x i)/sigma r
def pair (i j : Idx) (x : Quad) (r : ℝ) :=
  φ (x i)*φ (cond i x r j)/sigma r
def cond₂ (i j : Idx) (x : Quad) (r : ℝ) :=
  cond j (cond i x r) (step r)
def factor (r : ℝ) := (sigma r * sigma (step r))⁻¹

variable {r : ℝ} {n : ℕ}

theorem sigma_pos (r : ℝ) : 0 < sigma r :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem denom_pos (r : ℝ) : 0 < max (1/8) (1-r) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem Safe.down (h : Safe n r) {u : ℝ} (hu : u ∈ Icc 0 r) : Safe n u :=
  ⟨hu.1, lt_of_le_of_lt (by gcongr; exact hu.2) h.2⟩

theorem Safe.two (h : Safe n r) (hn : 2 ≤ n) : Safe 2 r :=
  ⟨h.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h.1) h.2⟩

theorem Safe.half (h : Safe 2 r) : r < 1/2 := by
  have hh := h.2
  norm_num at hh
  linarith

theorem step_eq (h : Safe 2 r) : step r = r/(1-r) := by
  rw [step,max_eq_right (by linarith [h.half])]

theorem sigma_sq (h : Safe 2 r) : sigma r ^ 2 = 1-r^2 := by
  have hp : (1:ℝ)/8 ≤ 1-r^2 := by nlinarith [h.half,h.1]
  rw [sigma,max_eq_right hp,Real.sq_sqrt (by linarith)]

theorem Safe.next (h : Safe (n+2) r) : Safe (n+1) (step r) := by
  have hh := h.two (by omega)
  have he : 0 < 1-r := by linarith [hh.half]
  rw [step_eq hh]
  refine ⟨div_nonneg h.1 he.le,?_⟩
  rw [←mul_div_assoc,div_lt_iff₀ he]
  have hb := h.2
  push_cast at hb ⊢
  linarith

theorem phi_deriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  unfold φ bell
  exact (((((hasDerivAt_id' x).pow 2).div_const 2).neg.exp).div_const _).congr_deriv
    (by norm_num;ring)

theorem phi_cont : Continuous φ := bell_cont.div_const _

theorem sigma_cont : Continuous sigma :=
  Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (continuous_id.pow 2)))

theorem step_cont : Continuous step :=
  continuous_id.div (continuous_const.max (continuous_const.sub continuous_id)) (fun r => (denom_pos r).ne')

theorem cond_cont (i : Idx) : Continuous fun p : Quad × ℝ => cond i p.1 p.2 :=
  continuous_pi fun j => (((continuous_apply j).comp continuous_fst).add
    (continuous_snd.mul ((continuous_apply i).comp continuous_fst))).div
    (sigma_cont.comp continuous_snd) (fun p => (sigma_pos p.2).ne')

theorem pair_cont (i j : Idx) : Continuous fun p : Quad × ℝ => pair i j p.1 p.2 :=
  ((phi_cont.comp ((continuous_apply i).comp continuous_fst)).mul
    (phi_cont.comp ((continuous_apply j).comp (cond_cont i)))).div
    (sigma_cont.comp continuous_snd) (fun p => (sigma_pos p.2).ne')

theorem cond₂_cont (i j : Idx) : Continuous fun p : Quad × ℝ => cond₂ i j p.1 p.2 :=
  (cond_cont j).comp ((cond_cont i).prodMk (step_cont.comp continuous_snd))

theorem step_deriv (h : Safe 2 r) : HasDerivAt step (1/(1-r)^2) r := by
  have he : (1:ℝ)/8 < 1-r := by linarith [h.half]
  refine HasDerivAt.congr_of_eventuallyEq
    (((hasDerivAt_id' r).fun_div ((hasDerivAt_id' r).const_sub 1) (by linarith)).congr_deriv ?_) ?_
  · ring
  · filter_upwards [eventually_lt_nhds (show r < 1-1/8 by linarith)] with u hu
    exact congrArg (u / ·) (max_eq_right (by linarith : 1/8 ≤ 1-u))

theorem sigma_deriv (h : Safe 2 r) : HasDerivAt sigma (-r/sigma r) r := by
  have he : (1:ℝ)/8 < 1-r^2 := by nlinarith [h.half,h.1]
  have hd : HasDerivAt (fun t => 1-t^2) (-(2*r)) r :=
    (((hasDerivAt_id' r).pow 2).const_sub _).congr_deriv (by norm_num)
  have hp := sigma_pos r
  have hs : HasDerivAt Real.sqrt (2*sigma r)⁻¹ (1-r^2) := by
    have hsq := ((hasDerivAt_id' (√(1-r^2))).pow 2)
    have hq : √(1-r^2) = sigma r := by rw [sigma,max_eq_right he.le]
    refine HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt
      (hsq.congr_deriv (by simp [hq])) (by positivity) ?_
    filter_upwards [eventually_gt_nhds he] with t ht
    exact Real.sq_sqrt (by linarith)
  refine HasDerivAt.congr_of_eventuallyEq ((hs.comp r hd).congr_deriv (by field_simp)) ?_
  filter_upwards [hd.continuousAt.eventually (eventually_gt_nhds he)] with t ht
  exact congrArg Real.sqrt (max_eq_right ht.le)

theorem cond_r (i j : Idx) (x : Quad) (h : Safe 2 r) :
    HasDerivAt (fun u => cond i x u j) ((x i+r*x j)/(sigma r)^3) r := by
  have hp := sigma_pos r
  refine ((((hasDerivAt_id' r).mul_const (x i)).const_add (x j)).fun_div (sigma_deriv h) hp.ne').congr_deriv ?_
  field_simp
  nlinarith [congrArg (fun y => y*x i) (sigma_sq h)]

theorem cond₂_eq (i j k : Idx) (x : Quad) (h : Safe 2 r) :
    cond₂ i j x r k = (x k + step r*(x i+x j))*factor r := by
  have hp := sigma_pos r
  have hp' := sigma_pos (step r)
  have hr : r*(1+step r) = step r := by
    rw [step_eq h];field_simp [show 1-r ≠ 0 by linarith [h.half]];ring
  unfold cond₂ cond factor
  field_simp
  linarith [congrArg (fun y => y*x i) hr]

theorem cond₂_swap (i j : Idx) (x : Quad) (h : Safe 2 r) : cond₂ i j x r = cond₂ j i x r := by
  funext k
  rw [cond₂_eq i j k x h,cond₂_eq j i k x h,add_comm (x i)]

theorem pair_swap (i j : Idx) (x : Quad) (h : Safe 2 r) : pair i j x r = pair j i x r := by
  have hp := sigma_pos r
  have he : (x i)^2 + (cond i x r j)^2 = (x j)^2 + (cond j x r i)^2 := by
    unfold cond
    field_simp
    linarith [congrArg (fun y => y*(x i)^2) (sigma_sq h),congrArg (fun y => y*(x j)^2) (sigma_sq h)]
  unfold pair φ bell
  rw [div_mul_div_comm,div_mul_div_comm,←Real.exp_add,←Real.exp_add]
  congr 3
  linarith

end
end SAP.Lower.Gaussian
