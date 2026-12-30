/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsRows
public import SAP.RuntimeMenu

@[expose] public section

/-! Order the leaves from left to right. Ties in a menu go to the left,
so the winning action is the first leaf attaining the maximum. -/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

namespace Policy
open Cells Cells.Planner

variable {σ β α : Type}

def leaves : Menu σ β α → List (Action σ β α)
  | .one a => [a]
  | .fork l h => leaves l ++ leaves h

variable [DecidableEq σ] (r : Planner.Row σ)

def score (a : Action σ β α) := price r (.one a)

def winner : Menu σ β α → Action σ β α
  | .one a => a
  | .fork l h => if price r h ≤ price r l then winner l else winner h

theorem winner_mem (m : Menu σ β α) : winner r m ∈ leaves m := by
  induction m with
  | one => exact List.mem_cons_self
  | fork l h il ih =>
    rw [winner,leaves,List.mem_append]
    split
    · exact .inl il
    · exact .inr ih

theorem winner_value (m : Menu σ β α) : score r (winner r m) = price r m := by
  induction m with
  | one => rfl
  | fork l h il ih =>
    rw [winner,price]
    split
    next he => rw [il,max_eq_left he]
    next he => rw [ih,max_eq_right (not_le.mp he).le]

theorem dominates {m : Menu σ β α} {a : Action σ β α} (ha : a ∈ leaves m) :
    score r a ≤ price r m := by
  induction m with
  | one =>
    rw [leaves,List.mem_singleton] at ha
    subst a; exact le_rfl
  | fork l h il ih =>
    rw [leaves,List.mem_append] at ha
    rw [price]
    exact ha.elim (fun h => le_max_of_le_left (il h)) (fun h => le_max_of_le_right (ih h))

theorem first_at (m : Menu σ β α) :
    ∃ t, ((leaves m).filter fun a => decide (price r m ≤ score r a)) = winner r m :: t := by
  induction m with
  | one a => exact ⟨[],by simp [leaves,score,winner]⟩
  | fork l h il ih =>
    rw [leaves,List.filter_append,winner,price]
    split
    next he =>
      obtain ⟨t,ht⟩ := il
      rw [max_eq_left he,ht,List.cons_append]
      exact ⟨_,rfl⟩
    next he =>
      have hn : ((leaves l).filter fun a => decide (price r h ≤ score r a)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨hm,hv⟩ := List.mem_filter.mp ha
        exact he ((of_decide_eq_true hv).trans (dominates r hm))
      rw [max_eq_right (not_le.mp he).le,hn,List.nil_append]
      exact ih

theorem elected (m : Menu σ β α) :
    ∃ t, ((leaves m).filter fun a => decide (∀ b ∈ leaves m, score r b ≤ score r a)) =
      winner r m :: t := by
  obtain ⟨t,ht⟩ := first_at r m
  refine ⟨t,Eq.trans (List.filter_congr ?_) ht⟩
  intro a _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => (winner_value r m).symm.le.trans (h _ (winner_mem r m)),
    fun h b hb => (dominates r hb).trans h⟩

theorem winning_step [Fintype β] [DecidableEq β] (η cost : ℚ) (M : β → ℚ)
    (m : Menu σ β α) :
    execute η cost r M m = execute η cost r M (.one (winner r m)) := by
  induction m with
  | one => rfl
  | fork l h il ih =>
    conv_lhs => rw [execute]
    rw [winner]
    split <;> assumption

end Policy
end SAP.Runtime
