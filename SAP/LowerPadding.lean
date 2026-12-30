/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerReduction

@[expose] public section

/-! # Padding a nonempty test list by a fixed number of repetitions -/

namespace SAP.Lower.Tests
open Finset
variable {n₀ m₀ : ℕ} (T : Tests n₀ m₀) (h : ℕ)

noncomputable def index (n : ℕ) : Fin (h*n) ≃ Fin h × Fin n :=
  Fintype.equivOfCardEq (by simp)

private theorem repeated_fiber {n m : ℕ} (f : Fin n → Fin m) (s : Finset (Fin n)) (k : Fin (h*m)) :
    ((univ.filter fun i => (index h n i).2 ∈ s).filter
      fun i => (index h m).symm ((index h n i).1,f (index h n i).2) = k).card =
      (s.filter fun i => f i = (index h m k).2).card := by
  refine card_bij (fun i _ => (index h n i).2) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_filter.mp hi
    have he := (Equiv.symm_apply_eq _).mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp hl).2,congrArg Prod.snd he⟩
  · intro i hi j hj he
    have h₁ := (Equiv.symm_apply_eq _).mp (mem_filter.mp hi).2
    have h₂ := (Equiv.symm_apply_eq _).mp (mem_filter.mp hj).2
    exact (index h n).injective (Prod.ext (congrArg (fun z : Fin h × Fin m => z.1)
      (h₁.trans h₂.symm)) he)
  · intro j hj
    obtain ⟨hm,he⟩ := mem_filter.mp hj
    refine ⟨(index h n).symm ((index h m k).1,j),?_,?_⟩ <;> simp [hm,he]

noncomputable def pad : Tests (h*n₀) (h*m₀) where
  point i := T.point (index h n₀ i).2
  rank i := (index h m₀).symm ((index h n₀ i).1,T.rank (index h n₀ i).2)
  four k := by simpa [T.four] using repeated_fiber h T.rank univ k

theorem pad_count (a : Finset ℕ) :
    ((T.pad h).opened a).card = h*(T.opened a).card := by
  have he : (((T.pad h).opened a).image (index h n₀)) = univ ×ˢ T.opened a := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
    · intro hx
      have hm := (mem_filter.mp (mem_product.mp hx).2).2
      refine mem_image.mpr ⟨(index h n₀).symm x,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
      change T.point (index h n₀ ((index h n₀).symm x)).2 ∈ a
      simpa using hm
  rw [← card_image_of_injective _ (index h n₀).injective,he,card_product,card_univ,Fintype.card_fin]

theorem pad_reward (a : Finset ℕ) :
    reward (T.pad h).rank ((T.pad h).opened a) = h*reward T.rank (T.opened a) := by
  let w (k : Fin h × Fin m₀) := min 3 ((T.opened a).filter fun i => T.rank i = k.2).card
  have he : reward (T.pad h).rank ((T.pad h).opened a) = ∑ i, w (index h m₀ i) := by
    apply sum_congr rfl
    intro k _
    apply congrArg (min 3)
    have hu : (T.pad h).opened a = (univ.filter fun i => (index h n₀ i).2 ∈ T.opened a) := by
      ext x; simp only [opened,mem_filter,mem_univ,true_and];rfl
    rw [hu]
    exact repeated_fiber h T.rank (T.opened a) k
  rw [he,(index h m₀).sum_comp w,Fintype.sum_prod_type]
  simp [w,reward]

variable {ξ : ℚ}

theorem pad_yes (ht : T.Yes ξ) : (T.pad h).Yes ξ := by
  obtain ⟨a,hs,hw⟩ := ht
  refine ⟨a,?_,?_⟩
  · rw [T.pad_count]
    push_cast
    rw [hs]
    ring
  · rw [T.pad_reward]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hw (show (0 : ℚ) ≤ h by positivity)]

theorem pad_no {D : ℕ} (ht : T.No ξ D) : (T.pad h).No ξ D := by
  intro a
  simp only [T.pad_count,T.pad_reward,← mul_sum,Nat.cast_mul]
  have hp := mul_le_mul_of_nonneg_left (ht a) (show (0 : ℚ) ≤ h by positivity)
  have he (x : ℚ) : (h : ℚ)*max x 0 = max (h*x) 0 := by
    rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℚ) ≤ h),mul_zero]
  have hm := he ((↑(∑ k, (T.opened (a k)).card) : ℚ)-t*(D*n₀))
  rw [show (h : ℚ)*((↑(∑ k, (T.opened (a k)).card) : ℚ)-t*(D*n₀)) =
      h*(↑(∑ k, (T.opened (a k)).card) : ℚ)-t*(D*(h*n₀)) by ring] at hm
  rw [← hm]
  linarith

end SAP.Lower.Tests
