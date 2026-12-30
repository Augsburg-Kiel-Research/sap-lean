/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGScore

@[expose] public section

/-! # Continuous extension to the boundary of the probability cube -/

namespace SAP.Lower.Gaussian
open Set Filter Topology
noncomputable section

theorem raw_modulus (x y : Quad) (hx : inside x) (hy : inside y) :
    raw y - raw x ≤ 4 * dist y x := by
  let v : Quad := y-x
  have hd : ∀ t ∈ Icc (0:ℝ) 1, inside (along x v t) := by
    intro t ht i
    simp only [v,along,Pi.sub_apply]
    have h₀ := hx i
    have h₁ := hy i
    have he := ht.1
    have hu := ht.2
    rcases le_total (x i) (y i) with h|h
    · constructor <;> nlinarith [h₀.1,h₁.2]
    · constructor <;> nlinarith [h₁.1,h₀.2]
  obtain ⟨t,_,he⟩ := Primitive.slope_value _ _ zero_lt_one
    (fun t ht => raw_deriv x v t (hd t ht))
  have he' : along x v 1 = y := by funext i; simp [along,v]
  have he'' : along x v 0 = x := by funext i; simp [along]
  rw [slope_def_field,he',he'',sub_zero,div_one] at he
  rw [he,←show ((Finset.univ : Axes).card:ℝ) = 4 by simp,←nsmul_eq_mul,←Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := dist_le_pi_dist y x i
  rw [Real.dist_eq] at hi
  obtain ⟨hl,hu⟩ := gradient_range (along x v t) i
  exact (mul_le_of_le_one_left dist_nonneg hu).trans' (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hi) hl)

def extensions (x : Quad) := insert (0:ℝ) {a | ∃ y, inside y ∧ a = raw y - 4*dist y x}
def joint (x : Quad) := sSup (extensions x)

theorem extensions_nonempty (x : Quad) : (extensions x).Nonempty := ⟨0,Or.inl rfl⟩

theorem extensions_bdd (x : Quad) : BddAbove (extensions x) := by
  refine ⟨1,?_⟩
  rintro a (rfl|⟨y,_,rfl⟩)
  · exact zero_le_one
  · exact (sub_le_self _ (mul_nonneg (by norm_num) dist_nonneg)).trans (raw_range _).2

theorem joint_nonneg (x : Quad) : 0 ≤ joint x :=
  le_csSup (extensions_bdd x) (Or.inl rfl)

theorem joint_lower (x y : Quad) (hy : inside y) : raw y - 4*dist y x ≤ joint x :=
  le_csSup (extensions_bdd x) (Or.inr ⟨y,hy,rfl⟩)

theorem joint_eq {x : Quad} (hx : inside x) : joint x = raw x := by
  apply le_antisymm
  · refine csSup_le (extensions_nonempty _) ?_
    rintro a (rfl|⟨y,hy,rfl⟩)
    · exact (raw_range x).1
    · linarith [raw_modulus x y hx hy]
  · simpa only [dist_self,mul_zero,sub_zero] using joint_lower x x hx

theorem joint_modulus (x z : Quad) : joint x ≤ joint z + 4*dist x z := by
  refine csSup_le (extensions_nonempty _) ?_
  rintro a (rfl|⟨y,hy,rfl⟩)
  · exact add_nonneg (joint_nonneg _) (mul_nonneg (by norm_num) dist_nonneg)
  · linarith [joint_lower z y hy,dist_triangle y x z]

theorem joint_cont : Continuous joint := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε/4,by positivity,?_⟩
  intro z hz
  have h := joint_modulus x z
  rw [dist_comm] at h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [joint_modulus z x]

theorem raw_upper (x : Quad) (hx : inside x) (i : Idx) : raw x ≤ x i := by
  apply (bounded _ universe_card safe_four (scores x)).2.trans
  rw [product,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),show Φ (scores x i) = x i from cdf_score (hx i)]
  exact mul_le_of_le_one_right (hx i).1.le (product_range _ (scores x)).2

theorem joint_bottom (x : Quad) (i : Idx) (hi : x i = 0) : joint x = 0 := by
  refine le_antisymm (csSup_le (extensions_nonempty _) ?_) (joint_nonneg _)
  rintro a (rfl|⟨y,hy,rfl⟩)
  · exact le_rfl
  · have hh := dist_le_pi_dist y x i
    rw [hi,Real.dist_eq,sub_zero] at hh
    linarith [le_abs_self (y i),raw_upper y hy i,dist_nonneg (x := y) (y := x)]

theorem joint_top : joint (fun _ => 1) = 1 := by
  have hv : Tendsto (fun a => line (Φ a)) atTop (𝓝 (fun _ => 1)) :=
    tendsto_pi_nhds.mpr fun _ => cdf_limit
  refine tendsto_nhds_unique ((joint_cont.tendsto _).comp hv)
    ((top_limit (n := 2) universe_card safe_four).congr' ?_)
  filter_upwards with a
  change _ = joint (line (Φ a))
  rw [joint_eq (x := line (Φ a)) (fun _ => cdf_bounds a),raw,
    show scores (line (Φ a)) = line a from funext fun _ => score_cdf a]

theorem inside_near (x v : Quad) (s : ℝ) (hi : inside (along x v s)) :
    ∀ᶠ u in 𝓝 s, inside (along x v u) := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun t => along x v t i) := (continuous_apply i).comp (along_cont x v)
  exact hc.continuousAt.eventually (Ioo_mem_nhds (hi i).1 (hi i).2)

theorem joint_deriv (x v : Quad) (s : ℝ) (hi : inside (along x v s)) :
    HasDerivAt (fun u => joint (along x v u)) (firstOrder gradient x v s) s :=
  (raw_deriv x v s hi).congr_of_eventuallyEq ((inside_near x v s hi).mono fun _ h => joint_eq h)

end
end SAP.Lower.Gaussian
