/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerFourier

@[expose] public section

/-! # Exact eigenvalues of resampling noise -/

namespace SAP.Lower
open Finset Sampler
noncomputable section

theorem avg.sum {A B : Type} [Fintype A] [Fintype B] (g : A → B → ℝ) :
    (avg fun x => ∑ i, g x i) = ∑ i, avg fun x => g x i := by
  unfold avg
  rw [sum_comm,sum_mul]

theorem avg.mul {A : Type} [Fintype A] (c : ℝ) (g : A → ℝ) :
    (avg fun x => c*g x) = c*avg g := by
  unfold avg
  rw [←mul_sum,mul_assoc]

namespace Cube

def retention (s : ℕ) : ℝ := 1-1/(s:ℝ)
def changed {s : ℕ} (b : Bool) (a : Noise s) : Bool :=
  if resampled a then decide (fresh a.2 = 1) else b

theorem fresh_zero : (∑ c : Coin, chi (decide (fresh c = 1))) = 0 := by
  rw [Fintype.sum_sum_type]
  norm_num [fresh,chi]
  ring

theorem bit_noise {s : ℕ} (hs : 0 < s) (a b : Bool) :
    (avg fun r : Noise s => basis a (changed b r)) =
      (if a then retention s else 1) * basis a b := by
  have : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  cases a with
  | false => simp [basis,avg.const]
  | true =>
    have he : ∀ i : Fin s, (∑ c : Coin, chi (changed b (i,c))) =
        (Fintype.card Coin : ℝ) * chi b -
          (if i = ⟨0,hs⟩ then (Fintype.card Coin : ℝ) * chi b else 0) := by
      intro i
      by_cases hi : i.val = 0
      · have hk : i = ⟨0,hs⟩ := Fin.ext hi
        simpa [changed,resampled,hk] using fresh_zero
      · have hk : i ≠ ⟨0,hs⟩ := fun h => hi (congrArg Fin.val h)
        simp [changed,resampled,hk,hi]
    simp only [basis,ite_true,avg,Fintype.sum_prod_type,he,sum_sub_distrib,sum_const,
      card_univ,nsmul_eq_mul,Fintype.card_fin,sum_ite_eq',mem_univ,Noise,Fintype.card_prod,
      Nat.cast_mul,retention]
    have h := Fintype.card_ne_zero (α := Coin)
    field_simp

variable {L : Type} [Fintype L] [DecidableEq L]

def support (a : Cube L) := univ.filter fun i => a i = true
def degree (a : Cube L) := (support a).card

theorem smooth_character {s : ℕ} (hs : 0 < s) (a y : Cube L) :
    smooth s (character a) y = retention s ^ degree a * character a y := by
  change (avg fun n : L → Noise s => ∏ i, basis (a i) (changed (y i) (n i))) = _
  rw [avg.independent (fun i r => basis (a i) (changed (y i) r))]
  simp only [bit_noise hs,prod_mul_distrib,prod_ite,prod_const_one,mul_one,prod_const]
  rfl

theorem orthogonal (a b : Cube L) :
    (∑ y, weight y * character a y * character b y) = if a = b then 1 else 0 := by
  have ho : ∀ i j, (∑ y, law y * basis i y * basis j y) = if i = j then 1 else 0 := by
    intro i j
    have he : (√10 : ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
    cases i <;> cases j <;> norm_num [Fintype.sum_bool,law,basis,chi] <;>
      field_simp <;> nlinarith
  unfold weight character
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => law y * basis (a i) y * basis (b i) y)]
  simp only [ho,Fintype.prod_ite_zero,prod_const_one,←funext_iff]

theorem coeff_smooth {s : ℕ} (hs : 0 < s) (f : Cube L → ℝ) (a : Cube L) :
    coeff (smooth s f) a = retention s ^ degree a * coeff f a := by
  have he : ∀ y, smooth s f y =
      ∑ b, (coeff f b * retention s ^ degree b) * character b y := by
    intro y
    unfold smooth
    conv_lhs =>
      arg 1
      ext n
      rw [←inversion f]
    rw [avg.sum]
    refine sum_congr rfl fun b _ => ?_
    rw [avg.mul]
    change coeff f b * smooth s (character b) y = _
    rw [smooth_character hs,mul_assoc]
  conv_lhs => unfold coeff
  simp only [he,mul_sum]
  rw [sum_comm]
  have hh : ∀ y b, weight y * character a y *
      (coeff f b * retention s ^ degree b * character b y) =
      (weight y * character a y * character b y) * (coeff f b * retention s ^ degree b) :=
    fun _ _ => by ring
  simp only [hh,←sum_mul,orthogonal]
  simp [mul_comm]

end Cube
end
end SAP.Lower
