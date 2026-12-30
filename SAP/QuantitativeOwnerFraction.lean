/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPermit

@[expose] public section

/-!
Conversion from reserved lengths to fractional choices for one rank.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint} {U : Layout Q c}
namespace Trial
variable (T : Trial U)

variable [Fintype ι] {Z : Rack} {u : Finset ι}

theorem fractional_support (hs : u ⊆ T.tasks) (hu : ∀ i ∈ u, U.Good Z i) :
    ∃ x, Cells.Fractional Q.X Z.width accuracy x ∧
      Cells.fractionalValue Q.X x = u.sum T.prize ∧
      ∀ i p, 0 < x i p → i ∈ u ∧ U.scene.Permit Q.X Z.a Z.g i (Z.slot p) := by
  obtain ⟨y,hy⟩ := T.reserve hs hu
  let x := fun i p => if i ∈ u then y i p / Q.h i else 0
  have he (i : ι) (hi : i ∈ u) (p : Z.Id) : x i p = y i p / Q.h i := ite_eq_left hi
  have hn (i : ι) (hi : i ∉ u) (p : Z.Id) : x i p = 0 := ite_eq_right hi
  have hx (i : ι) (p : Z.Id) (hp : 0 < x i p) : i ∈ u ∧ p ∈ U.options Z i := by
    have hi : i ∈ u := by_contra fun h => hp.ne' (hn _ h _)
    rw [he i hi,lt_div_iff₀ (Q.X.pos i),zero_mul] at hp
    exact ⟨hi,hy.support _ hi _ hp⟩
  have row (i : ι) : ∑ p, x i p = if i ∈ u then T.pay i else 0 := by
    by_cases hi : i ∈ u
    · simp only [he i hi,ite_eq_left hi,← Owner.sum_div,hy.row i hi]
      exact mul_div_cancel_right₀ _ (Q.X.pos i).ne'
    simp only [hn i hi,ite_eq_right hi,sum_const_zero]
  refine ⟨x,⟨Z.width_pos,?_,?_,?_,?_⟩,?_,fun i p hp => ⟨(hx _ _ hp).1,U.permit (hu _ (hx _ _ hp).1)
    (hx _ _ hp).2⟩⟩
  · intro i p
    by_cases hi : i ∈ u
    · rw [he i hi]
      exact div_nonneg (hy.positive i hi p) (Q.X.pos i).le
    rw [hn i hi]
  · intro i
    rw [row]
    split
    next hi => exact (T.limits (hs hi)).2
    exact zero_le_one
  · exact fun _ _ hp => (mem_filter.mp (hx _ _ hp).2).2.2
  · intro p t
    let s := u.filter fun i => Q.X.Active i t
    have hl := hy.load s (filter_subset _ _) t (fun _ hi => (mem_filter.mp hi).2) p
    rw [one_mul] at hl
    apply le_trans _ hl
    have sub : s ⊆ univ := subset_univ s
    rw [← sum_subset sub (f := fun i => x i p * Cells.demand Q.X t i) (by
      intro i _ hi
      by_cases h : i ∈ u
      · have ht : ¬Q.X.Active i t := fun ht => hi (mem_filter.mpr ⟨h,ht⟩)
        rw [Cells.demand,ite_eq_right ht,mul_zero]
      rw [hn i h,zero_mul])]
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    rw [Cells.demand,ite_eq_left ht,he i hi]
    exact div_mul_cancel₀ _ (Q.X.pos i).ne'
  unfold Cells.fractionalValue
  simp only [← mul_sum,row,mul_ite,mul_zero,← sum_filter]
  rw [show univ.filter (fun i => i ∈ u) = u by ext; simp]
  rfl

theorem fractional (hs : u ⊆ T.tasks) (hu : ∀ i ∈ u, U.Good Z i) :
    ∃ x, Cells.Fractional Q.X Z.width accuracy x ∧
      Cells.fractionalValue Q.X x = u.sum T.prize ∧
      ∀ i p, 0 < x i p → U.scene.Permit Q.X Z.a Z.g i (Z.slot p) := by
  obtain ⟨x,hx,hv,hp⟩ := T.fractional_support hs hu
  exact ⟨x,hx,hv,fun i p h => (hp i p h).2⟩

end Trial
end
end SAP.Quantitative.Owner
