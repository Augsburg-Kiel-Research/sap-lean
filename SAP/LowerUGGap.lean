/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGGame

@[expose] public section

/-! # From the binary language gap to the two-sided game promise -/

namespace SAP.Lower.Tape.UG
open OAI.UniqueGamesTheorem OAI.UniqueGamesTheorem.Foundations
open Target Explicit.MachineOutputContract

variable {l n : ℕ}

theorem count_eq (a : Fin n → Fin l) (cs : List (Constraint n l)) :
    countSatisfied a cs = ∑ i : Fin cs.length, if (cs.get i).satisfied a then 1 else 0 := by
  induction cs with
  | nil => simp [countSatisfied]
  | cons c cs ih =>
    rw [countSatisfied,ih]
    exact (Fin.sum_univ_succ (n := cs.length) (fun i =>
      if ((c :: cs).get i).satisfied a then (1:ℕ) else 0)).symm

variable (g : Target.Instance l)

theorem nonempty : 0 < g.constraints.length := List.length_pos_iff.mpr g.nonempty

theorem tally (a : Fin g.vertices → Fin l) :
    (countSatisfied a g.constraints : ℝ) =
      ∑ i, if (game g).vote a i = a ((game g).right i) then (1:ℝ) else 0 := by
  rw [count_eq,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Constraint.satisfied,decide_eq_true_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rfl

theorem high {α : ℚ} {ε : ℝ} (h : ε ≤ α)
    (hy : ∃ a, 1-ε ≤ (countSatisfied a g.constraints : ℝ) / g.constraints.length) :
    (game g).High α := by
  obtain ⟨a,ha⟩ := hy
  have hp := (show (0:ℝ) < g.constraints.length by exact_mod_cast nonempty g)
  have he := (le_div_iff₀ hp).mp ha
  have ht := tally g a
  refine ⟨a,a,?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Fintype.card_fin]
  have hc : (∑ i, ((↑(if (game g).vote a i ≠ a ((game g).right i) then (1:ℚ) else 0) : ℝ) +
      (if (game g).vote a i = a ((game g).right i) then (1:ℝ) else 0))) = g.constraints.length := by
    have hu : ∀ i, ((↑(if (game g).vote a i ≠ a ((game g).right i) then (1:ℚ) else 0) : ℝ) +
        (if (game g).vote a i = a ((game g).right i) then (1:ℝ) else 0)) = 1 := by
      intro i
      by_cases hh : (game g).vote a i = a ((game g).right i) <;> simp [hh]
    simp only [hu];simp
  rw [Finset.sum_add_distrib,←ht] at hc
  linarith [mul_le_mul_of_nonneg_right h hp.le]

theorem low {β δ : ℝ} (h : δ ≤ β) (S : SimpleBipartite g)
    (hn : ∀ a, (countSatisfied a g.constraints : ℝ) / g.constraints.length ≤ δ) :
    (game g).Low β := by
  intro a c
  let z := fun i => if S.side i then c i else a i
  have hp := (show (0:ℝ) < g.constraints.length by exact_mod_cast nonempty g)
  have hu := (div_le_iff₀ hp).mp ((hn z).trans h)
  rw [tally] at hu
  rw [Fintype.card_fin]
  apply le_trans (le_of_eq ?_) hu
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Game.vote,game,z,S.sourceSide,S.targetSide,Bool.false_eq_true,ite_false,ite_true];rfl

end SAP.Lower.Tape.UG
