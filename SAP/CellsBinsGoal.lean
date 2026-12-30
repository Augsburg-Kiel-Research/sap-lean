/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsGap

@[expose] public section

/-! The profit needed from an explicit sweep, in the unscaled input units and at the original capacity. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

open Cutoff (e n cast_e)
def prize (t : ℕ) :=
  Q.X.value Q.H + Q.X.value Q.F +
    (1-e)^2*(Q.X.value Q.P.M/2 + Q.X.value Q.P.I + Q.X.value Q.transfer) +
    (1-11*accuracy)*(weight*Q.X.value (Q.keep t))

def benchmark := Q.X.value Q.H + Q.X.value Q.F + Q.X.value Q.P.M/2 + Q.X.value Q.P.I +
  (1-6*rate)*Q.X.value Q.S

def expected := score Q.P Q.y Q.D Q.a (widths Q.P Q.y Q.a) Q.c

theorem benchmark_ge (t : ℕ) (h : (1-e)*Q.X.value Q.near ≤ Q.X.value (Q.keep t)) :
    Q.benchmark - 2*e*Q.X.value Q.P.s ≤ Q.prize t := by
  have he : 1-6*rate ≤ (1-11*accuracy)*weight*(1-e) := by
    norm_num [weight,rate,accuracy,e,n]
  have hw : 1-6*rate ≤ (1-e)^2 := by norm_num [rate,e,n]
  have hh : 1-2*e ≤ (1-e)^2 := by norm_num [e,n]
  have hp : 0 ≤ (1-11*accuracy)*weight := by norm_num [weight,rate,accuracy]
  have ht : Q.X.value Q.P.M/2 + Q.X.value Q.P.I ≤ Q.X.value Q.P.s := by
    linarith only [Q.P.parts,Q.X.value_nonneg Q.P.H,Q.X.value_nonneg Q.P.M,
      Q.X.value_nonneg Q.P.J,Q.X.value_nonneg Q.P.S]
  unfold benchmark prize
  rw [←Q.partition]
  linarith only [mul_le_mul_of_nonneg_left h hp,mul_le_mul_of_nonneg_right he
    (Q.X.value_nonneg Q.near),mul_le_mul_of_nonneg_right hw (Q.X.value_nonneg Q.transfer),
    mul_le_mul_of_nonneg_right hh (Q.X.value_nonneg Q.P.M),
    mul_le_mul_of_nonneg_right hh (Q.X.value_nonneg Q.P.I),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ e by norm_num [e,n])]

theorem normalized (hp : 0 < Q.X.value Q.P.s) :
    Q.expected * (Q.X.value Q.P.s:ℝ) = 3*Q.benchmark := by
  have he := (Rat.cast_pos (K := ℝ) |>.mpr hp).ne'
  change (Price.wt Q.P Q.H + Price.wt Q.P Q.P.M/2 + Price.wt Q.P Q.P.I +
    (1-6*err)*Price.wt Q.P Q.S + Price.wt Q.P Q.F)*_ = _
  unfold Price.wt Cutoff.share benchmark
  push_cast
  rw [rate_eq]
  unfold X
  field_simp
  ring

theorem covered (hp : 0 < Q.X.value Q.P.s) {answers : List (Answer ι)}
    (hh : ∀ t ∈ range n, ∃ b ∈ answers, Q.prize t ≤ Q.X.value b.tasks) :
    Covers Q.X Q.P.s answers Q.expected := by
  obtain ⟨t,ht,he⟩ := Q.shifted
  obtain ⟨b,hb,hv⟩ := hh _ ht
  have hv' := Rat.cast_le (K := ℝ) |>.mpr ((Q.benchmark_ge t he).trans hv)
  rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,cast_e] at hv'
  refine ⟨b,hb,?_⟩
  rw [sub_mul,Q.normalized hp]
  linarith only [hv',mul_nonneg (show 0 ≤ f by norm_num [f])
      (Rat.cast_nonneg (K := ℝ) |>.mpr hp.le)]

end View
end
end SAP.Quantitative.Saturation
