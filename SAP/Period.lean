/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Levels

@[expose] public section

namespace SAP.Contact
open Finset
variable {α : Type} {s : Finset α} {m : ℕ}

theorem shift_ne {i a : ℕ} (ha : a < m) (h : i % m ≠ a) :
    (i + (m-a)) % m ≠ 0 := by
  rw [← Nat.mod_add_mod]
  have lt := Nat.mod_lt i (Nat.zero_lt_of_lt ha)
  rcases lt_or_gt_of_ne h with h|h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show i % m + (m-a) = (i % m - a) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem period_eq {i j : ℕ} (hi : i % m ≠ 0) (hj : j % m ≠ 0)
    (ij : i ≤ j + 1) (ji : j ≤ i + 1) : i/m = j/m := by
  rcases lt_trichotomy i j with h|h|h
  · rw [show j = i+1 by omega] at hj ⊢
    exact (Nat.succ_div_of_mod_ne_zero hj).symm
  · rw [h]
  · rw [show i = j+1 by omega] at hi ⊢
    exact Nat.succ_div_of_mod_ne_zero hi

/-- Shift the level origin so deletion of every m-th level is cheap.
The additive charge is measured against the input to this step. -/
theorem cheap (X : Instance α) (s : Finset α) (d : α → ℕ) (pos : 0 < m) :
    ∃ (t : Finset α) (z : ℕ), t ⊆ s ∧
      (∀ i ∈ t, (d i + z) % m ≠ 0) ∧
      (m : ℚ)*(X.value s - X.value t) ≤ X.value s := by
  classical
  let f (a : ℕ) := X.value (s.filter (fun i => d i % m = a))
  have eq : ∑ a ∈ range m, f a = X.value s := by
    simp only [f,Instance.value,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ =>
      sum_ite_eq_of_mem _ _ (fun _ => X.profit i) (mem_range.mpr (Nat.mod_lt _ pos))
  obtain ⟨a,ha,least⟩ := (range m).exists_min_image f (nonempty_range_iff.mpr pos.ne')
  have cost : (m : ℚ)*f a ≤ X.value s := by
    have := sum_le_sum least
    rw [eq,sum_const,card_range,nsmul_eq_mul] at this
    exact this
  refine ⟨s.filter (fun i => ¬ d i % m = a),m-a,filter_subset _ _,
    fun i hi => shift_ne (mem_range.mp ha) (mem_filter.mp hi).2,?_⟩
  have split : f a + X.value (s.filter (fun i => ¬ d i % m = a)) = X.value s :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [show X.value s - _ = f a from sub_eq_iff_eq_add.mpr split.symm]

end SAP.Contact
