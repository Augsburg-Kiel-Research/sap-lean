/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPadding

@[expose] public section

/-! # The finite gap reduction for arbitrary nonempty lists -/

namespace SAP.Lower.Tests

/-- The padding factor depends only on the separation parameter. -/
theorem padding_parameter {ξ : ℚ} (hξ : 0 < ξ) :
    ∃ k : ℕ, ∀ n : ℕ, 0 < n →
    Replication (7*k*n) ((7*k*n)*(7*k*n)^2) ((7*k*n)^2) (2*k*n) ξ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (100/ξ)
  have he := (div_lt_iff₀ hξ).mp hk
  have hp : 0 < k := Nat.cast_pos (α := ℚ) |>.mp ((div_pos (by norm_num) hξ).trans hk)
  refine ⟨k,?_⟩
  intro n hn
  refine ⟨by positivity,?_,rfl,rfl,?_⟩
  · have h₁ : k ≤ 7*k*n :=
      (show k ≤ 7*k by omega).trans (by simpa using Nat.mul_le_mul_left (7*k) hn)
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr h₁) hξ.le]
  · unfold p t;push_cast;ring

theorem all_lists {ρ ξ : ℚ} (hρ : 1 ≤ ρ) (hs : Separates ρ ξ) :
    ∃ k : ℕ, ∀ {n m : ℕ} (T : Tests n m), 0 < n →
      let N := 7*k*n
      ∃ G : Gadget (N*N^2) (7*k*m*N^2) (2*k*n), G.D = N^2 ∧
        ∀ s y, G.scaled.Approx ρ s y →
        (T.Yes ξ → (b+f+2*ξ)*(N*N^2 : ℕ)*profitScale < G.scaled.value s) ∧
        (T.No ξ (N^2) → G.scaled.value s ≤ (b+f+2*ξ)*(N*N^2 : ℕ)*profitScale) := by
  obtain ⟨k,hk⟩ := padding_parameter hs.1
  refine ⟨k,?_⟩
  intro n m T hn N
  obtain ⟨G,he,ha⟩ := (T.pad (7*k)).reduction (hk n hn)
  refine ⟨G,he,?_⟩
  intro s y hy
  obtain ⟨hl,hu⟩ := ha ρ hρ hs s y hy
  exact ⟨fun h => hl (T.pad_yes _ h),fun h => hu (T.pad_no _ h)⟩

end SAP.Lower.Tests
