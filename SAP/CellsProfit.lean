/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGuarantee

@[expose] public section

/-!
# Guessing the maximum supported profit

Consider an optimal fractional assignment on a fixed comparison path.
It suffices to compare with assignments supported on the same pairs.
Every such pair can be used at unit weight on its own.
-/

namespace SAP.Cells
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {I : Instance ι} {w : κ → ℚ} {η : ℚ} {x : ι → κ → ℚ}

def singletonWeight (i : ι) (c : κ) (j : ι) (d : κ) : ℚ :=
  if j = i ∧ d = c then 1 else 0

theorem single_profit (I : Instance ι) (i : ι) (c : κ) :
    fractionalValue I (singletonWeight i c) = I.profit i := by
  simp [fractionalValue,singletonWeight,ite_and,mul_ite]

theorem Fractional.single (A : Fractional I w η x) (h1 : η ≤ 1/32)
    {i : ι} {c : κ} (hx : 0 < x i c) : Fractional I w η (singletonWeight i c) := by
  refine ⟨A.positive,?_,?_,?_,?_⟩
  · intro j d
    unfold singletonWeight
    split <;> norm_num
  · intro j
    by_cases hj : j = i <;> simp [singletonWeight,hj]
  · intro j d hd
    by_cases he : j = i ∧ d = c
    · obtain ⟨rfl,rfl⟩ := he
      exact A.small _ _ hx
    · simp [singletonWeight,he] at hd
  · intro d t
    by_cases he : d = c
    · subst d
      have hw := (A.positive c).le
      have hη : 0 < η := by
        by_contra! h
        have hδ := (delta_le_cube η).trans (show η^3 ≤ 0 by
          rw [pow_succ]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
        exact not_le_of_gt (I.pos i) ((A.small _ _ hx).trans (mul_nonpos_of_nonpos_of_nonneg hδ hw))
      have hb : delta η ≤ 1 :=
        (delta_le_cube η).trans (pow_le_one₀ hη.le (by linarith))
      have ht := (A.small _ _ hx).trans (mul_le_of_le_one_left hw hb)
      simp only [singletonWeight,and_true,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']
      unfold demand
      split <;> assumption
    · simpa [singletonWeight,he] using (A.positive d).le

def OptimalSupport (I : Instance ι) (w : κ → ℚ) (η : ℚ) (x : ι → κ → ℚ) : Prop :=
  ∀ y, Fractional I w η y → (∀ i c, 0 < y i c → 0 < x i c) →
    fractionalValue I y ≤ fractionalValue I x

theorem profit_guess {N : ℕ} (hN : Fintype.card ι ≤ N)
    (A : Fractional I w η x) (h1 : η ≤ 1/32) (opt : OptimalSupport I w η x)
    (hx : 0 < fractionalValue I x) :
    ∃ i : ι, 0 < I.profit i ∧ (∃ c, 0 < x i c) ∧
      (∀ j c, 0 < x j c → I.profit j ≤ I.profit i) ∧
      (Fintype.card ι:ℚ) * I.profit i ≤ N * fractionalValue I x := by
  let s := univ.filter fun j => ∃ c, 0 < x j c
  have hn : s.Nonempty := by
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hx.ne'
    obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero hj
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,c,lt_of_le_of_ne (A.nonneg j c)
      (fun he => hc (by rw [← he,mul_zero]))⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image s I.profit hn
  obtain ⟨c,hc⟩ := (mem_filter.mp hi).2
  have hv := opt _ (A.single h1 hc) (by
    intro j d hd
    by_cases he : j = i ∧ d = c
    · obtain ⟨rfl,rfl⟩ := he
      exact hc
    · simp [singletonWeight,he] at hd)
  rw [single_profit] at hv
  refine ⟨i,?_,⟨c,hc⟩,fun j d hj => hmax j (mem_filter.mpr ⟨mem_univ _,d,hj⟩),
    mul_le_mul (by exact_mod_cast hN) hv (I.profit_nonneg i) (by positivity)⟩
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hx.ne'
  obtain ⟨d,_,hd⟩ := exists_ne_zero_of_sum_ne_zero hj
  have hp := lt_of_le_of_ne (I.profit_nonneg j) (fun he => hd (by rw [← he,zero_mul]))
  have hpos := lt_of_le_of_ne (A.nonneg j d) (fun he => hd (by rw [← he,mul_zero]))
  exact hp.trans_le (hmax j (mem_filter.mpr ⟨mem_univ _,d,hpos⟩))

end SAP.Cells
