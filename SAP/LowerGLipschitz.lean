/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGCompact

@[expose] public section

/-! # Lipschitz continuity of the Hessian on every interior box -/

namespace SAP.Lower.Gaussian
open Set
noncomputable section

theorem box_segment {η : ℝ} (x y : Quad) (hx : InBox η x) (hy : InBox η y)
    (B : ℝ) (hb : 0 < B) (t : ℝ) (ht : t ∈ Icc 0 B) :
    InBox η (along x (fun i => (y i-x i)/B) t) := by
  intro i
  have he : along x (fun i => (y i-x i)/B) t i = (1-t/B)*x i + (t/B)*y i := by
    unfold along
    ring
  have h₀ : 0 ≤ t/B := div_nonneg ht.1 hb.le
  have h₁ : 0 ≤ 1-t/B := sub_nonneg.mpr (by rw [div_le_iff₀ hb,one_mul]; exact ht.2)
  rw [he]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (hx i).1 h₁,mul_le_mul_of_nonneg_left (hy i).1 h₀]
  · linarith [mul_le_mul_of_nonneg_left (hx i).2 h₁,mul_le_mul_of_nonneg_left (hy i).2 h₀]

theorem entry_lip {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, InBox η x → InBox η y →
      ∀ B : ℝ, (∀ i, |x i-y i| ≤ B) → ∀ i j k, i ≠ j →
        |entry x i j k-entry y i j k| ≤ M*B := by
  obtain ⟨M,hM,he⟩ := termD_bound hη
  refine ⟨M,hM,?_⟩
  intro x y hx hy B hb i j k h
  rcases ((abs_nonneg _).trans (hb i)).eq_or_lt with h₀|h₀
  · have hh : x = y := funext fun l =>
      sub_eq_zero.mp (abs_nonpos_iff.mp ((hb l).trans h₀.ge))
    rw [hh,sub_self,abs_zero,←h₀,mul_zero]
  let v : Quad := fun l => (y l-x l)/B
  have hv : ∀ l, |v l| ≤ 1 := by
    intro l
    unfold v
    rw [abs_div,abs_of_pos h₀,div_le_iff₀ h₀,one_mul,abs_sub_comm]
    exact hb l
  have hs : ∀ t ∈ Icc 0 B, InBox η (along x v t) := box_segment x y hx hy B h₀
  have hi : ∀ t ∈ Icc 0 B, inside (along x v t) := by
    intro t ht l
    have hh := hs t ht l
    exact ⟨hη.trans_le hh.1,by linarith [hh.2]⟩
  obtain ⟨t,ht,ht'⟩ := Primitive.slope_value _ _ h₀ (fun t ht =>
    entry_deriv x v t (hi t ht) i j k h)
  have he' : along x v B = y := by
    funext l
    simp only [along,v]
    field_simp
    ring
  have he'' : along x v 0 = x := by funext l; simp [along]
  rw [slope_def_field,he',he'',sub_zero] at ht'
  rw [abs_sub_comm,(div_eq_iff h₀.ne').mp ht',abs_mul,abs_of_pos h₀]
  exact mul_le_mul_of_nonneg_right (he _ _ (hs _ ht) hv i j k) h₀.le

theorem hessian_lip (η : ℝ) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, InBox η x → InBox η y → ∀ B : ℝ, (∀ i, |x i-y i| ≤ B) →
      ∀ i j, |hessian x i j - hessian y i j| ≤ M*B := by
  obtain ⟨M,hM,he⟩ := entry_lip hη
  refine ⟨M,hM,?_⟩
  intro x y hx hy B hb i j
  by_cases h : i = j
  · subst j
    rw [hessian,hessian,ite_eq_left rfl,ite_eq_left rfl,←mul_sub,←Finset.sum_sub_distrib,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/6)]
    have hh : |∑ k ∈ Finset.univ.erase i, (entry x i k i - entry y i k i)| ≤
        (Finset.univ.erase i).card • (M*B) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ (fun k hk =>
        he x y hx hy B hb i k i (Finset.mem_erase.mp hk).1.symm))
    rw [erase_card,nsmul_eq_mul] at hh
    rw [show ((3:ℕ):ℝ) = 3 by norm_num] at hh
    linarith [abs_nonneg (∑ k ∈ Finset.univ.erase i, (entry x i k i - entry y i k i))]
  · rw [hessian,hessian,ite_eq_right h,ite_eq_right h]
    exact he x y hx hy B hb i j j h

theorem shape : Shape joint gradient hessian where
  continuous := joint_cont.continuousOn
  bottom x _ := joint_bottom x
  top := joint_top
  first := joint_deriv
  second := joint_second
  symmetric x _ := hessian_symm x
  offdiag x _ := hessian_nonneg x
  scaled x _ := ⟨weights x,weight_pos x,hessian_scaled x⟩
  lip η hη _ := hessian_lip η hη

end
end SAP.Lower.Gaussian
