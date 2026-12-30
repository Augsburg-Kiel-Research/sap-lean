/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGadget

@[expose] public section

/-! # Instance size, total profit and exact scaling of the storage reduction -/

namespace SAP.Lower.Gadget
open Finset

variable {n m P : ℕ} (G : Gadget n m P)

theorem sum_jobs {M : Type} [AddCommMonoid M] (w : Job n m P → M) :
    ∑ j, w j = w .upper + (w .lower + (w .upperComplement + (w .lowerComplement +
      ((∑ i, w (.g i)) + ((∑ i, w (.h i)) + ((∑ i, w (.a i)) +
      ((∑ i, w (.bar i)) + ((∑ i, w (.startGuard i)) + ((∑ i, w (.endGuard i)) +
      ((∑ k, ∑ i, w (.reward k i)) + ((∑ i, w (.early i)) + ∑ i, w (.late i)))))))))))) := by
  rw [← (Job.proxyTypeEquiv n m P).sum_comp w]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  rfl

include G in
theorem sizes : P ≤ n ∧ G.D ≤ n ∧ n ≤ Fintype.card (Job n m P) ∧
    Fintype.card (Job n m P) ≤ 15*n ∧ 4*n+m+2 ≤ 7*n := by
  have hp := G.positive
  have hd := G.large
  have hm := G.four
  have h := G.copies
  have hP : 0 < P := by
    by_contra! h'
    have hzero := congrArg (fun x => x*G.D) (show P=0 by omega)
    simp only [zero_mul] at hzero
    omega
  have h₁ := Nat.mul_le_mul_left P (show 1 ≤ G.D by omega)
  have h₂ := Nat.mul_le_mul_right G.D hP
  rw [job_count]
  omega

theorem pd : (P : ℚ)*G.D = p*n := by
  have h : (7 : ℚ)*(P*G.D) = 2*n := by exact_mod_cast G.copies
  unfold p t
  linarith

theorem total : G.raw.value univ = b*n+p*n-2*P+3*(n : ℚ)/4 := by
  have h₁ : ((n-1 : ℕ) : ℚ) = n-1 := by rw [Nat.cast_sub G.positive,Nat.cast_one]
  have h₂ : (n : ℚ) = 4*m := by exact_mod_cast G.four
  change (∑ j, G.profit j) = _
  rw [sum_jobs]
  simp only [profit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h₁]
  push_cast
  linarith [total_profit G.pd]

theorem missing_anchor_bound {s : Finset (Job n m P)}
    (h : Job.upper ∉ s ∨ Job.lower ∉ s) :
    G.raw.value s ≤ b*n+p*n-2*P+3*(n : ℚ)/4-u*n := by
  have hu (j : Job n m P) (hj : j ∉ s) :
      G.profit j+G.raw.value s ≤ G.raw.value univ := by
    have hh := G.raw.value_mono (subset_univ (insert j s))
    unfold SAP.Instance.value at *
    rw [sum_insert hj] at hh
    exact hh
  rcases h with h | h
  · have hh := hu .upper h
    rw [profit,G.total] at hh
    linarith
  · have hh := hu .lower h
    rw [profit,G.total] at hh
    linarith

theorem scaled_value (s : Finset (Job n m P)) :
    G.scaled.value s = profitScale * G.raw.value s := by
  unfold SAP.Instance.value
  rw [mul_sum]
  rfl

theorem scaled_feasible (s : Finset (Job n m P)) :
    G.scaled.Feasible s ↔ G.raw.Feasible s := by
  have hp : (0 : ℝ) < heightScale n := by exact_mod_cast G.scale_pos
  constructor
  · rintro ⟨y,h⟩
    refine ⟨fun i => y i/heightScale n,fun i hi => div_nonneg (h.bottom i hi) hp.le,?_,?_⟩
    · intro i hi
      have hh := h.top i hi
      change y i+↑((heightScale n : ℚ)*G.height i) ≤ (↑((heightScale n : ℚ)*G.raw.capacity) : ℝ) at hh
      push_cast at hh
      change y i/heightScale n+(G.height i : ℝ) ≤ G.raw.capacity
      rw [← le_sub_iff_add_le,div_le_iff₀ hp]
      linarith
    · intro i hi j hj ne hm
      have hh := h.sep i hi j hj ne hm
      change y i+↑((heightScale n : ℚ)*G.height i) ≤ y j ∨
        y j+↑((heightScale n : ℚ)*G.height j) ≤ y i at hh
      push_cast at hh
      change y i/heightScale n+(G.height i : ℝ) ≤ y j/heightScale n ∨
        y j/heightScale n+(G.height j : ℝ) ≤ y i/heightScale n
      rcases hh with hh | hh
      · left; field_simp; linarith
      · right; field_simp; linarith
  · rintro ⟨y,h⟩
    refine ⟨fun i => heightScale n*y i,fun i hi => mul_nonneg hp.le (h.bottom i hi),?_,?_⟩
    · intro i hi
      change heightScale n*y i+↑((heightScale n : ℚ)*G.height i) ≤
        (↑((heightScale n : ℚ)*G.raw.capacity) : ℝ)
      push_cast
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h.top i hi) hp.le
    · intro i hi j hj ne hm
      change heightScale n*y i+↑((heightScale n : ℚ)*G.height i) ≤ heightScale n*y j ∨
        heightScale n*y j+↑((heightScale n : ℚ)*G.height j) ≤ heightScale n*y i
      push_cast
      rw [← mul_add,← mul_add]
      exact (h.sep i hi j hj ne hm).imp (fun hu => mul_le_mul_of_nonneg_left hu hp.le)
        (fun hu => mul_le_mul_of_nonneg_left hu hp.le)

theorem profit_bound (j : Job n m P) : G.scaled.profit j ≤ ↑(11200000*n : ℕ) := by
  have hh : G.profit j ≤ 4*n := by
    have hn : (1 : ℚ) ≤ n := by exact_mod_cast G.positive
    have hd : (G.D : ℚ) ≤ n := by exact_mod_cast G.sizes.2.1
    cases j <;> simp only [profit,constants.2.1,constants.2.2.1,slope] <;> linarith
  change (profitScale : ℚ)*G.profit j ≤ _
  unfold profitScale
  push_cast
  linarith

end SAP.Lower.Gadget
