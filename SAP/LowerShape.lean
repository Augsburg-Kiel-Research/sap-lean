/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCalculus

@[expose] public section

/-! # Shape of a comparison function from derivative identities -/

namespace SAP.Lower
open Set
noncomputable section

def inside (x : Quad) := ∀ j, 0 < x j ∧ x j < 1

def along (x v : Quad) (s : ℝ) : Quad := fun j => x j + s*v j

def firstOrder (g : Quad → Quad) (x v : Quad) (s : ℝ) :=
  ∑ i, g (along x v s) i * v i

def secondOrder (H : Quad → Fin 4 → Fin 4 → ℝ) (x v : Quad) (s : ℝ) :=
  ∑ i, ∑ j, H (along x v s) i j * v i * v j

/-- Conditions on a four-dimensional distribution function, its gradient
and Hessian. The last condition is local Lipschitz continuity of the Hessian
on every interior box. -/
structure Shape (J : Quad → ℝ) (g : Quad → Quad) (H : Quad → Fin 4 → Fin 4 → ℝ) : Prop where
  continuous : ContinuousOn J {x | InBox 0 x}
  bottom : ∀ x, InBox 0 x → ∀ i, x i = 0 → J x = 0
  top : J (fun _ => 1) = 1
  first : ∀ x v s, inside (along x v s) →
    HasDerivAt (fun t => J (along x v t)) (firstOrder g x v s) s
  second : ∀ x v s, inside (along x v s) →
    HasDerivAt (firstOrder g x v) (secondOrder H x v s) s
  symmetric : ∀ x, inside x → ∀ i j, H x i j = H x j i
  offdiag : ∀ x, inside x → ∀ i j, i ≠ j → 0 ≤ H x i j
  scaled : ∀ x, inside x → ∃ r : Quad,
    (∀ i, 0 < r i) ∧ ∀ i, ∑ j, cov i j * H x i j * r j = 0
  lip : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x y, InBox η x → InBox η y → ∀ B : ℝ, (∀ i, |x i-y i| ≤ B) →
      ∀ i j, |H x i j - H y i j| ≤ M*B

namespace Shape
variable {J : Quad → ℝ} {g : Quad → Quad} {H : Quad → Fin 4 → Fin 4 → ℝ}
    (A : Shape J g H)
include A

theorem hessian_nonneg (x : Quad) (hx : inside x) (i j : Fin 4) : 0 ≤ H x i j := by
  by_cases h : i = j
  · subst j
    obtain ⟨r,hr,hz⟩ := A.scaled x hx
    have hl := hz i
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),cov,ite_eq_left rfl,one_mul] at hl
    have hn : (∑ j ∈ Finset.univ.erase i, cov i j * H x i j * r j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have he := (Finset.mem_erase.mp hj).1.symm
      rw [cov,ite_eq_right he]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (A.offdiag x hx i j he)) (hr j).le
    exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ H x i i*r i) (hr i)
  · exact A.offdiag x hx _ _ h

theorem monotone_first (x v : Quad) (hv : ∀ j, 0 ≤ v j)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, inside (along x v s)) :
    MonotoneOn (firstOrder g x v) (Ioo 0 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with h|h
  · exact h ▸ le_rfl
  have he : Icc a b ⊆ Ioo (0:ℝ) 1 := fun r hr => ⟨ha.1.trans_le hr.1,hr.2.trans_lt hb.2⟩
  obtain ⟨s,hs,hh⟩ := exists_hasDerivAt_eq_slope (firstOrder g x v) (secondOrder H x v) h
    (fun s ht => (A.second x v s (hi s (he ht))).continuousAt.continuousWithinAt)
    (fun s ht => A.second x v s (hi s (he (Ioo_subset_Icc_self ht))))
  have hm := A.hessian_nonneg _ (hi s (he (Ioo_subset_Icc_self hs)))
  have hp : 0 ≤ secondOrder H x v s := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hm i j) (hv i)) (hv j)
  exact sub_nonneg.mp (((eq_div_iff (sub_pos.mpr h).ne').mp hh) ▸
    mul_nonneg hp (sub_pos.mpr h).le)

theorem support (x v : Quad) (hv : ∀ j, 0 ≤ v j)
    (hc : ∀ s ∈ Icc (0:ℝ) 1, InBox 0 (along x v s))
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, inside (along x v s))
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :
    J (along x v a) + firstOrder g x v a*(b-a) ≤ J (along x v b) := by
  have he : Continuous (along x v) :=
    continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  exact supporting_line (fun z => J (along x v z)) (firstOrder g x v)
    (A.continuous.comp he.continuousOn (fun s h => hc s h))
    (fun s h => A.first x v s (hi s h)) (A.monotone_first x v hv hi) ha _ hb

end Shape
end
end SAP.Lower
