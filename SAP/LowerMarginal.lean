/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGames

@[expose] public section

/-! # The row marginal is the biased product measure -/

namespace SAP.Lower.Cube
open Finset Sampler
noncomputable section

def atomBit (z : Atom) (j : Fin 4) := decide (Column.bit (column z) j = 1)

theorem atom_law (j : Fin 4) (b : Bool) :
    (avg fun z => if atomBit z j = b then (1:ℝ) else 0) = law b := by
  have he : ∀ i : Fin 4, ∀ k : Fin 5,
      atomBit (.inr (i,k)) j = decide (i = j) := by
    intro i k
    by_cases h : i = j <;> simp [atomBit,column,Column.bit,h]
  have hs : ∀ i : Fin 4, (if decide (i = j) = false then (1:ℝ) else 0) =
      1 - (if i = j then 1 else 0) := by
    intro i;by_cases h : i = j <;> simp [h]
  have h1 : atomBit (.inl ()) j = true := by simp [atomBit,column,Column.bit]
  unfold avg
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  cases b <;> simp only [he,hs,decide_eq_true_eq,sum_const,card_univ,nsmul_eq_mul,←mul_sum,
      sum_sub_distrib] <;> norm_num [h1,Atom,law]

variable {L : Type} [Fintype L] [DecidableEq L]

def expect (g : Cube L → ℝ) := ∑ y, weight y * g y

theorem row_prob (j : Fin 4) (y : Cube L) :
    (avg fun z => if input z j = y then (1:ℝ) else 0) = weight y := by
  have he := avg.independent (fun i (z : Atom) => if atomBit z j = y i then (1:ℝ) else 0)
  have he' : ∀ z : L → Atom, (∀ i, atomBit (z i) j = y i) ↔ input z j = y :=
    fun z => funext_iff.symm
  simpa only [Fintype.prod_ite_zero,prod_const_one,he',atom_law,weight] using he

theorem row_expect (j : Fin 4) (g : Cube L → ℝ) :
    (avg fun z => g (input z j)) = expect g := by
  have he : ∀ z : L → Atom, g (input z j) =
      ∑ y, g y * (if input z j = y then 1 else 0) := by
    intro z
    simp
  simp only [he,avg.sum,avg.mul,row_prob]
  unfold expect
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem mean_expect (g : Cube L → ℝ) : mean g = expect g := by
  unfold mean
  rw [avg.swap]
  simp only [row_expect,avg.const]

theorem expect_const (c : ℝ) : (expect fun _ : Cube L => c) = c := by
  unfold expect
  rw [←sum_mul,weight_sum,one_mul]

theorem expect_sum {A : Type} [Fintype A] (g : Cube L → A → ℝ) :
    (expect fun y => ∑ a, g y a) = ∑ a, expect fun y => g y a := by
  unfold expect
  simp only [mul_sum]
  rw [sum_comm]

theorem expect_mono {f g : Cube L → ℝ} (h : ∀ y, f y ≤ g y) : expect f ≤ expect g :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (weight_nonneg y)

end
end SAP.Lower.Cube
