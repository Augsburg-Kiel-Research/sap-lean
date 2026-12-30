/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGameGap

@[expose] public section

/-! # Finite averages and independence -/

namespace SAP.Lower
open Finset
noncomputable section

def avg {A : Type} [Fintype A] (g : A → ℝ) :=
  (∑ a, g a) * (Fintype.card A : ℝ)⁻¹

namespace avg
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem congr {g h : A → ℝ} (he : ∀ a, g a = h a) : avg g = avg h := by
  rw [funext he]

theorem prod (g : A × B → ℝ) : avg g = avg fun a => avg fun b => g (a,b) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,← sum_mul]
  ring

theorem swap (g : A → B → ℝ) :
    (avg fun a => avg fun b => g a b) = avg fun b => avg fun a => g a b := by
  simp only [avg,← sum_mul]
  rw [sum_comm]
  ring

theorem equiv (e : A ≃ B) (g : B → ℝ) : (avg fun a => g (e a)) = avg g := by
  unfold avg
  rw [e.sum_comp,Fintype.card_congr e]

theorem const [Nonempty A] (c : ℝ) : (avg fun _ : A => c) = c := by
  have hp := Fintype.card_ne_zero (α := A)
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem unit {g : A → ℝ} (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) : 0 ≤ avg g ∧ avg g ≤ 1 := by
  unfold avg
  have h := sum_le_sum (s := univ) (fun a _ => (hg a).2)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine ⟨mul_nonneg (sum_nonneg fun a _ => (hg a).1) (by positivity),?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
  by_cases hp : Fintype.card A = 0
  · simp [hp]
  · exact (mul_inv_cancel₀ (by positivity)).le

theorem independent [DecidableEq I] (g : I → A → ℝ) :
    (avg fun y : I → A => ∏ i, g i (y i)) = ∏ i, avg (g i) := by
  unfold avg
  simp only [prod_mul_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,
    Nat.cast_pow,inv_pow]

theorem coordinate [DecidableEq I] [Nonempty A] (i : I) (g : A → ℝ) :
    (avg fun y : I → A => g (y i)) = avg g := by
  let e := Equiv.piSplitAt i (fun _ => A)
  rw [show (fun y : I → A => g (y i)) = (fun y => (fun z => g z.1) (e y)) from rfl,
    equiv e (fun z => g z.1),prod]
  exact congr fun x => const (A := {j : I // j ≠ i} → A) (g x)

theorem two_samples [DecidableEq I] (g : (I → A) → (I → B) → ℝ) :
    (avg fun a => avg fun b => g a b) =
    avg fun z : I → A × B => g (fun i => (z i).1) (fun i => (z i).2) := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)
  have he := equiv e (fun z => g z.1 z.2)
  rw [prod] at he
  exact he.symm

end avg
end
end SAP.Lower
