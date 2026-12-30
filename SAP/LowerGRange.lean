/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGRule
public import SAP.LowerGDiagonal

@[expose] public section

/-! # Range and monotonicity of the joint distribution -/

namespace SAP.Lower.Gaussian
open Primitive Set Filter Topology
noncomputable section

def Bounded (n : ℕ) := ∀ {S : Axes}, S.card = n → ∀ {r : ℝ}, Safe n r → ∀ x,
  0 ≤ C n S x r ∧ C n S x r ≤ product S x

variable {n : ℕ} {S : Axes} {r : ℝ}

theorem product_range (S : Axes) (x : Quad) : 0 ≤ product S x ∧ product S x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (cdf_bounds _).1.le),
    by
      unfold product
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi]
        exact (mul_le_of_le_one_right (cdf_bounds _).1.le ih).trans (cdf_bounds _).2.le⟩

theorem affine_path (x y : Quad) (s : ℝ) : Path (along x y) (fun _ => y) s := by
  refine ⟨continuous_pi (fun i => continuous_const.add (continuous_id.mul continuous_const)),
    continuous_const,Eventually.of_forall fun t i => ?_⟩
  exact (((hasDerivAt_id' t).mul_const (y i)).const_add (x i)).congr_deriv (one_mul _)

theorem monotone_of (hb : Bounded (n+1)) (hs : S.card = n+2) (hr : Safe (n+2) r) :
    Monotone (fun x => C (n+2) S x r) := by
  intro x y hxy
  let v : Quad := y-x
  have hd := fun t => fixed_rule hs (affine_path x v t) hr
  obtain ⟨t,_,he⟩ := slope_value _ _ zero_lt_one (fun t _ => hd t)
  have he' : along x v 1 = y := by funext i; simp [along,v]
  have he'' : along x v 0 = x := by funext i; simp [along]
  rw [slope_def_field,he',he'',sub_zero,div_one] at he
  apply sub_nonneg.mp
  rw [he]
  refine Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg
    (sub_nonneg.mpr (hxy i)) (phi_pos _).le) ?_
  have hi' : (S.erase i).card = n+1 := by rw [Finset.card_erase_of_mem hi,hs];omega
  exact (hb hi' hr.next _).1

theorem Safe.twice (h : Safe (n+2) r) : Safe n (step (step r)) := by
  cases n with
  | zero => exact ⟨div_nonneg h.next.1 (denom_pos _).le,by simp⟩
  | succ n => exact h.next.next

theorem phi_le (x : ℝ) : φ x ≤ φ 0 := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp [bell,Real.exp_le_one_iff]
  positivity

theorem sigma_lower (r : ℝ) : 1/4 ≤ sigma r := by
  have h : (1:ℝ)/8 ≤ max (1/8) (1-r^2) := le_max_left _ _
  have hs := Real.sq_sqrt (show 0 ≤ max (1/8) (1-r^2) by linarith)
  unfold sigma
  nlinarith [Real.sqrt_nonneg (max (1/8) (1-r^2))]

theorem two_range (hb : Bounded n) (hs : S.card = n+2) (hr : Safe (n+2) r) (x : Quad)
    (i : Idx) (hi : i ∈ S) (j : Idx) (hj : j ∈ S.erase i) :
    0 ≤ two (C n) S x r i j ∧ two (C n) S x r i j ≤ 4 * φ (x i) * φ 0 := by
  have hc : ((S.erase i).erase j).card = n := by
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi,hs];omega
  have hv := hb hc hr.twice (cond₂ i j x r)
  have hp : 0 ≤ pair i j x r := (div_pos (mul_pos (phi_pos _) (phi_pos _)) (sigma_pos _)).le
  refine ⟨mul_nonneg hp hv.1,(mul_le_of_le_one_right hp
    (hv.2.trans (product_range _ _).2)).trans ?_⟩
  unfold pair
  rw [div_le_iff₀ (sigma_pos r)]
  calc
    _ ≤ φ (x i) * φ 0 := mul_le_mul_of_nonneg_left (phi_le _) (phi_pos _).le
    _ = 4*φ (x i)*φ 0*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sigma_lower r)
      (mul_nonneg (mul_nonneg (by norm_num) (phi_pos _).le) (phi_pos _).le)

theorem flux_nonneg (hb : Bounded n) (hs : S.card = n+2) (hr : Safe (n+2) r) (x : Quad) :
    0 ≤ flux (C n) S x r :=
  div_nonneg (Finset.sum_nonneg fun i hi =>
    Finset.sum_nonneg fun j hj => (two_range hb hs hr x i hi j hj).1) (by norm_num)

def decay (n : ℕ) (a : ℝ) := ((n+2:ℝ)*(n+1)*(4*φ a*φ 0))/2

theorem flux_le (hb : Bounded n) (hs : S.card = n+2) (hr : Safe (n+2) r) (a : ℝ) :
    flux (C n) S (line a) r ≤ decay n a := by
  unfold flux decay pairs
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [mul_assoc,←show (S.card:ℝ) = n+2 by rw [hs];push_cast;rfl,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have he : ((S.erase i).card:ℝ) = n+1 := by
    rw [Finset.card_erase_of_mem hi,hs,show n+2-1=n+1 by omega]; push_cast;rfl
  rw [←he,←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun j hj => (two_range hb hs hr (line a) i hi j hj).2

end
end SAP.Lower.Gaussian
