/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerFraction

@[expose] public section

/-!
A common shift loses at most an e fraction of the full credit-weighted profit.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint} {U : Layout Q c}
namespace Trial
variable (T : Trial U)


def keep (a : ℕ) := T.tasks.filter fun i => Tiny.omitted (level (U.size i) / 8) ≠ a
def groupSet (a : ℕ) (g : ℤ) := (T.keep a).filter fun i => Palette.rank a (U.size i) = g

open Cutoff (n e)
theorem shifted : ∃ a ∈ range n, (1-e)*T.tasks.sum T.prize ≤ (T.keep a).sum T.prize := by
  let lost (a : ℕ) := ∑ i ∈ T.tasks,
    if omitted (level (U.size i) / 8) = a then T.prize i else 0
  have avg : ∑ a ∈ range n, lost a ≤ ∑ _a ∈ range n, e*T.tasks.sum T.prize := by
    unfold lost
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul,←mul_assoc,
      show (n:ℚ)*e = 1 from Tiny.trial.unit,one_mul]
    exact le_of_eq (sum_congr rfl fun i _ => sum_ite_eq_of_mem _ _ _ (omitted_mem _))
  obtain ⟨a,ha,hl⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr shifts_pos.ne') avg
  have he : lost a + (T.keep a).sum T.prize = T.tasks.sum T.prize := by
    unfold lost keep
    rw [← sum_filter]
    exact sum_filter_add_sum_filter_not _ _ _
  exact ⟨a,ha,by linarith only [he,hl]⟩

variable [Fintype ι]

theorem rank_sum (a : ℕ) (R : ℚ) :
    ∑ g ∈ Scene.ranks Q.X R a, (T.groupSet a g).sum T.prize = (T.keep a).sum T.prize := by
  simp only [groupSet,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => sum_ite_eq_of_mem _ _ _
    (mem_image_of_mem _ (U.scalar (T.small (mem_filter.mp hi).1) R))

theorem group_score {a : ℕ} (ha : a ∈ range n) {R : ℚ}
    (he : Q.P.r = R) (hr : 2*R < Q.X.capacity) {m : ℕ}
    (S : Cells.Schedule Q.X m) (g : ℤ) :
    (1-11*accuracy)*(T.groupSet a g).sum T.prize ≤
      Q.X.value (U.scene.single S hr.le a g).tasks := by
  let Z : Rack := ⟨R,a,g,ha⟩
  have hs : T.groupSet a g ⊆ T.tasks := (filter_subset _ _).trans (filter_subset _ _)
  have hu : ∀ i ∈ T.groupSet a g, U.Good Z i := by
    intro i hi
    exact ⟨T.small (hs hi),(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2,he⟩
  obtain ⟨x,hx,hv,hp⟩ := T.fractional hs hu
  rw [← hv]
  exact U.scene.single_score S hr.le a g hx hp

end Trial
end
end SAP.Quantitative.Owner
