/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGTails

@[expose] public section

/-! # The joint distribution in probability coordinates -/

namespace SAP.Lower.Gaussian
open Set Filter Topology
noncomputable section

def scores (x : Quad) : Quad := fun i => score (x i)
def weights (x : Quad) : Quad := fun i => φ (scores x i)
def speed (x v : Quad) : Quad := fun i => v i / weights x i
def raw (x : Quad) := C 4 Finset.univ (scores x) (1/6)
def gradient (x : Quad) : Quad := fun i =>
  C 3 (Finset.univ.erase i) (cond i (scores x) (1/6)) (1/5)

theorem weight_pos (x : Quad) (i : Idx) : 0 < weights x i := phi_pos _

theorem universe_card : (Finset.univ : Axes).card = 4 := by simp

theorem erase_card (i : Idx) : (Finset.univ.erase i).card = 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),universe_card]

theorem safe_three : Safe 3 (1/5) := by norm_num [Safe]

theorem gradient_range (x : Quad) (i : Idx) : 0 ≤ gradient x i ∧ gradient x i ≤ 1 :=
  C_range (erase_card i) safe_three _

theorem along_cont (x v : Quad) : Continuous (along x v) := (affine_path x v 0).position

theorem score_path (x v : Quad) (s : ℝ) (hi : inside (along x v s)) :
    ∃ y w : ℝ → Quad, Path y w s ∧ y =ᶠ[𝓝 s] (fun u => scores (along x v u)) ∧
      w s = speed (along x v s) v := by
  let lo := fun i => along x v s i / 2
  let up := fun i => (1 + along x v s i) / 2
  have hc : ∀ i, Continuous (fun t => along x v t i) :=
    fun i => (continuous_apply i).comp (along_cont x v)
  let a := fun t i => max (lo i) (min (up i) (along x v t i))
  have ha : ∀ i, Continuous (fun t => a t i) :=
    fun i => continuous_const.max (continuous_const.min (hc i))
  have he : ∀ t i, a t i ∈ Ioo (0:ℝ) 1 := by
    intro t i
    have hh := hi i
    exact ⟨lt_of_lt_of_le (by unfold lo;linarith [hh.1]) (le_max_left _ _),
      max_lt (by unfold lo;linarith [hh.2]) (lt_of_le_of_lt (min_le_left _ _)
        (by unfold up;linarith [hh.2]))⟩
  let y : ℝ → Quad := fun t i => score (a t i)
  let w : ℝ → Quad := fun t i => v i/φ (y t i)
  have hy : ∀ i, Continuous (fun t => y t i) :=
    fun i => continuous_iff_continuousAt.mpr fun t =>
      (score_deriv (he t i)).continuousAt.comp (f := fun t => a t i) (ha i).continuousAt
  have hw : Continuous w := continuous_pi fun i =>
    continuous_const.div (phi_cont.comp (hy i)) (fun t => (phi_pos _).ne')
  have hb : ∀ᶠ t in 𝓝 s, ∀ i, a t i = along x v t i := by
    refine eventually_all.mpr fun i => ?_
    have hl : lo i < along x v s i := by unfold lo;linarith [(hi i).1]
    have hu : along x v s i < up i := by unfold up;linarith [(hi i).2]
    filter_upwards [(hc i).continuousAt.eventually (Ioo_mem_nhds hl hu)] with t ht
    exact (congrArg (max (lo i)) (min_eq_right ht.2.le)).trans (max_eq_right ht.1.le)
  refine ⟨y,w,⟨continuous_pi hy,hw,?_⟩,?_,?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr hb] with t ht
    intro i
    have hd : HasDerivAt (fun u => a u i) (v i) t :=
      ((affine_path x v t).atPoint i).congr_of_eventuallyEq (ht.mono fun _ h => h i)
    refine ((score_deriv (he t i)).comp t hd).congr_deriv ?_
    simp only [w,y,div_eq_mul_inv,mul_comm]
  · filter_upwards [hb] with t ht
    funext i
    exact congrArg score (ht i)
  · funext i
    simp only [w,speed,weights,y,hb.self_of_nhds i,scores]

theorem raw_deriv (x v : Quad) (s : ℝ) (hi : inside (along x v s)) :
    HasDerivAt (fun u => raw (along x v u)) (firstOrder gradient x v s) s := by
  obtain ⟨y,w,hp,hy,hw⟩ := score_path x v s hi
  refine HasDerivAt.congr_of_eventuallyEq
    ((fixed_rule universe_card hp safe_four).congr_deriv ?_) ?_
  · rw [hy.eq_of_nhds,hw]
    unfold grad firstOrder
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := phi_pos (scores (along x v s) i)
    simp only [speed,weights,step_sixth,gradient,div_mul_cancel₀ _ he.ne']
    rw [mul_comm]
  · filter_upwards [hy] with t ht
    rw [ht]
    rfl

theorem raw_range (x : Quad) : 0 ≤ raw x ∧ raw x ≤ 1 := C_range universe_card safe_four _

end
end SAP.Lower.Gaussian
