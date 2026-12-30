/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerNoise

@[expose] public section

/-! # Influence bounds from the spectrum of the noise operator -/

namespace SAP.Lower.Cube
open Finset
noncomputable section

def Decay (s h : ℕ) (K : ℝ) :=
  ∀ n : ℕ, h ≤ n → (n : ℝ) * (retention s ^ n)^2 ≤ K

variable {L : Type} [Fintype L] [DecidableEq L]

/-- At threshold 0 this is the usual influence. Threshold h+1 takes
only terms of degree strictly greater than h. -/
def influence (h : ℕ) (f : Cube L → ℝ) (i : L) :=
  ∑ a : Cube L, if a i = true ∧ h ≤ degree a then coeff f a ^ 2 else 0

theorem influence_nonneg (h : ℕ) (f : Cube L → ℝ) (i : L) :
    0 ≤ influence h f i := by
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem sum_influence (h : ℕ) (f : Cube L → ℝ) :
    ∑ i, influence h f i =
    ∑ a, if h ≤ degree a then (degree a : ℝ) * coeff f a ^ 2 else 0 := by
  unfold influence
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : h ≤ degree a
  · simp only [ha,and_true,ite_true,←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  · simp [ha]

theorem total {s h : ℕ} (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K) (hd : Decay s h K)
    (f : Cube L → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∑ i, influence h (smooth s f) i ≤ K := by
  rw [sum_influence]
  refine le_trans ?_ (mul_le_of_le_one_right hK (energy f hf))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i ha
    rw [coeff_smooth hs,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd _ ha) (sq_nonneg _)
  · positivity

omit [DecidableEq L] in
theorem degree_permute (π : L ≃ L) (a : Cube L) : degree (permute π a) = degree a := by
  unfold degree support
  rw [card_filter,card_filter]
  exact π.symm.sum_comp (fun i => if a i then 1 else 0)

omit [DecidableEq L] in
theorem weight_permute (π : L ≃ L) (y : Cube L) : weight (permute π y) = weight y :=
  π.symm.prod_comp (fun i => law (y i))

omit [DecidableEq L] in
theorem character_permute (π : L ≃ L) (a y : Cube L) :
    character (permute π a) (permute π y) = character a y :=
  π.symm.prod_comp (fun i => basis (a i) (y i))

theorem coeff_permute (π : L ≃ L) (f : Cube L → ℝ) (a : Cube L) :
    coeff (f ∘ permute π) a = coeff f (permute π a) := by
  let e := π.arrowCongr (Equiv.refl Bool)
  unfold coeff
  conv_rhs => rw [←e.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  change _ = weight (permute π y) * character (permute π a) (permute π y) * f (permute π y)
  rw [weight_permute,character_permute]
  rfl

theorem influence_permute (π : L ≃ L) (f : Cube L → ℝ) (h : ℕ) (i : L) :
    influence h (f ∘ permute π) i = influence h f (π i) := by
  let e := π.arrowCongr (Equiv.refl Bool)
  unfold influence
  conv_rhs => rw [←e.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  have hd : degree (e a) = degree a := degree_permute π a
  have he : e a (π i) = a i := by simp [e]
  rw [hd,he,coeff_permute]
  rfl

end
end SAP.Lower.Cube
