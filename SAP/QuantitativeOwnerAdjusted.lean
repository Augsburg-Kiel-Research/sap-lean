/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerRank

@[expose] public section

/-!
Rational accounting of gap losses, omitted ranks and the approximation of the individual palettes.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint} {U : Layout Q c}
namespace Trial
variable (T : Trial U)


open Cutoff (e n)
def core (Q : Data ι) := Q.X.value Q.P.M/2 + Q.X.value Q.P.I

def adjusted := Q.X.value Q.H + Q.X.value U.G + core Q + T.tasks.sum T.prize
def benchmark := Q.X.value Q.H + Q.X.value U.G + (1-e)^2*core Q +
    (1-11*accuracy)*((1-e)*T.tasks.sum T.prize)

theorem prize_nonneg : 0 ≤ T.tasks.sum T.prize :=
  sum_nonneg fun _ hi => mul_nonneg (Q.X.profit_nonneg _) (T.limits hi).1

theorem prize_le : T.tasks.sum T.prize ≤ Q.X.value Q.P.s :=
  (sum_le_sum (fun i hi => mul_le_of_le_one_right (Q.X.profit_nonneg i) (T.limits hi).2)).trans
    (Q.X.value_mono (fun _ hi => (Data.propsS (T.small hi)).2.2.1))

theorem core_nonneg (Q : Data ι) : 0 ≤ core Q :=
  add_nonneg (div_nonneg (Q.X.value_nonneg _) (by norm_num)) (Q.X.value_nonneg _)

theorem core_le (Q : Data ι) : core Q ≤ Q.X.value Q.P.s := by
  change Q.P.X.value Q.P.M/2 + Q.P.X.value Q.P.I ≤ Q.P.X.value Q.P.s
  linarith only [Q.P.parts,Q.P.X.value_nonneg Q.P.H,Q.P.X.value_nonneg Q.P.M,
    Q.P.X.value_nonneg Q.P.J,Q.P.X.value_nonneg Q.P.S]

theorem budget : 3*T.adjusted - (1/2^90)*Q.X.value Q.P.s ≤ 3*T.benchmark := by
  unfold adjusted benchmark
  have hh : 1-1/2^94 ≤ (1-e)^2 := by norm_num [e,n]
  have hw : 1-1/2^94 ≤ (1-11*accuracy)*(1-e) := by norm_num [e,n,accuracy]
  linarith only [T.prize_le,core_le Q,Q.X.value_nonneg Q.P.s,
    mul_le_mul_of_nonneg_right hh (core_nonneg Q),mul_le_mul_of_nonneg_right hw T.prize_nonneg]

def bonus := ∑ i ∈ T.extra, Q.X.profit i * T.credit i

theorem prize_sum : T.tasks.sum T.prize = Q.X.value (Q.ordinary c) + T.bonus := by
  rw [tasks,sum_union T.separate]
  congr 1
  · exact sum_congr rfl fun _ hi => by rw [prize,pay,ite_eq_left hi,mul_one]
  exact sum_congr rfl fun _ hi => by
    rw [prize,pay,ite_eq_right (disjoint_left.mp T.separate.symm hi)]

theorem ordinary_loss (Q : Data ι) (c : Paint) :
    Q.X.value Q.S - Q.X.value (Q.charged c) - Q.X.value (Q.border c) ≤
      Q.X.value (Q.ordinary c) := by
  have sub : Q.charged c ∪ Q.border c ⊆ Q.S := by
    intro i hi
    rcases mem_union.mp hi with h|h <;> exact Data.side_in (mem_filter.mp h).1
  have h₁ : Q.X.value (Q.ordinary c) + Q.X.value (Q.charged c ∪ Q.border c) = Q.X.value Q.S :=
    sum_sdiff sub
  have h₂ : Q.X.value (Q.charged c ∪ Q.border c) + Q.X.value (Q.charged c ∩ Q.border c) =
      Q.X.value (Q.charged c) + Q.X.value (Q.border c) := sum_union_inter
  linarith only [h₁,h₂,Q.X.value_nonneg (Q.charged c ∩ Q.border c)]

end Trial
end
end SAP.Quantitative.Owner
