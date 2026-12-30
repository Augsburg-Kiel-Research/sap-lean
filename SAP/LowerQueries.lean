/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerAveraging

@[expose] public section

/-! # Four-query columns and completeness -/

namespace SAP.Lower

open Finset

/-- The extra atom is the all-ones vector. -/
abbrev Column := Option (Fin 4)

namespace Column

def bit (w : Column) (i : Fin 4) : ℚ := if w = none ∨ w = some i then 1 else 0
def prob (w : Column) : ℚ := if w = none then 1/21 else 5/21

theorem positive (w : Column) : 0 < prob w := by cases w <;> norm_num [prob]

theorem total : ∑ w, prob w = 1 := by
  rw [Fintype.sum_option]
  norm_num [prob]

theorem marginal (i : Fin 4) : ∑ w, prob w * bit w i = p := by
  rw [Fintype.sum_option]
  norm_num [prob,bit,mul_ite,p,t]

theorem pair (i j : Fin 4) (h : i ≠ j) :
    ∑ w, prob w * bit w i * bit w j = 1/21 := by
  rw [Fintype.sum_option]
  have he : ∀ k : Fin 4, prob (some k) * bit (some k) i * bit (some k) j = 0 := by
    intro k
    by_cases hk : k = i
    · subst k; simp [bit,h]
    · simp [bit,hk]
  simp only [he,sum_const_zero,add_zero]
  norm_num [prob,bit]

theorem correlation (i j : Fin 4) (h : i ≠ j) :
    ((∑ w, prob w * bit w i * bit w j) - p^2) / (p*(1-p)) = -1/6 := by
  rw [pair _ _ h]
  norm_num [p,t]

theorem covered (w : Column) : ∃ i : Fin 4, bit w i = 1 := by
  cases w with
  | none => exact ⟨0,by simp [bit]⟩
  | some i => exact ⟨i,by simp [bit]⟩

end Column

namespace Tests

variable {n m : ℕ} (T : Tests n m)

theorem rejected_open {a : Finset ℕ} {k : Fin m} (hk : k ∈ T.rejected a)
    {i : Fin n} (hi : T.rank i = k) : T.point i ∈ a := by
  have he : (T.opened a).filter (fun j => T.rank j = k) =
      univ.filter (fun j => T.rank j = k) :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _))
      ((T.four k).trans (mem_filter.mp hk).2.symm).le
  have hm : i ∈ (T.opened a).filter (fun j => T.rank j = k) := by simp [he,hi]
  exact (mem_filter.mp (mem_filter.mp hm).1).2

/-- A column of the correctly labelled coordinate is read on all rows except
those with an unsatisfied edge or a resampling. The row probabilities are
fractions of the explicit list, including multiplicities. -/
theorem completeness (a : Finset ℕ) (idx : Fin m → Fin 4 → Fin n)
    (rank : ∀ k j, T.rank (idx k j) = k)
    (z : Fin m → Column) (bad noise : Fin 4 → Finset (Fin m))
    (hread : ∀ k j, k ∉ bad j → k ∉ noise j →
      Column.bit (z k) j = 1 → T.point (idx k j) ∉ a)
    (hmean : ((T.opened a).card : ℚ) = t*n)
    {α θ ξ : ℚ} (hb : ∀ j, ((bad j).card : ℚ) ≤ α*m)
    (hr : ∀ j, ((noise j).card : ℚ) ≤ θ*m) (hx : α+θ ≤ ξ) :
    T.Yes ξ := by
  have hs : T.rejected a ⊆ univ.biUnion (fun j => bad j ∪ noise j) := by
    intro k hk
    obtain ⟨j,hj⟩ := Column.covered (z k)
    refine mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
    by_contra hm
    simp only [mem_union,not_or] at hm
    exact hread k j hm.1 hm.2 hj (T.rejected_open hk (rank k j))
  have hl := (card_le_card hs).trans card_biUnion_le
  have hu : ((T.rejected a).card : ℚ) ≤ 4*(ξ*m) := calc
    _ ≤ ∑ j, ((bad j ∪ noise j).card : ℚ) := by exact_mod_cast hl
    _ ≤ ∑ _ : Fin 4, ξ*m := by
      refine sum_le_sum fun j _ => ?_
      have hc : ((bad j ∪ noise j).card : ℚ) ≤ (bad j).card + ((noise j).card : ℚ) :=
        by exact_mod_cast card_union_le (bad j) (noise j)
      linarith [hb j,hr j,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℚ) m)]
    _ = _ := by simp
  have he : (reward T.rank (T.opened a) : ℚ) + (T.rejected a).card = (T.opened a).card :=
    by exact_mod_cast T.reward_exact a
  have hn : (n : ℚ) = 4*m := by exact_mod_cast T.size
  exact ⟨a,hmean,by linarith [congrArg (fun x : ℚ => ξ*x) hn]⟩

end Tests
end SAP.Lower
