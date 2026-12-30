/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFrame

@[expose] public section

/-! Residuals are nonnegative, monotone and divisible by a single common denominator. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Policy Cells.Planner
set_option synthInstance.maxSize 512
namespace Frame
variable {D : Source} {s : Finset (Choice D)} {q : Frame D} {n : ℕ}

def profits (D : Source) := D.ids.map D.X.profit

structure Good (s : Finset (Choice D)) (n : ℕ) (q : Frame D) : Prop where
  subset : q.live ⊆ s
  old : ∀ i ∈ q.saved, i ∈ s
  len : q.saved.length ≤ n
  money : ∀ i ∈ q.live, 0 ≤ q.pay i ∧
    Bounded (modulus (profits D)) (2 ^ digits (profits D)) (q.pay i)

theorem Good.take (h : Good s n q) {i : Choice D} (hi : i ∈ q.live) :
    Good s (n+1) (q.take i) := by
  refine ⟨(filter_subset _ _).trans h.subset,?_,Nat.succ_le_succ h.len,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|hm
    · exact h.subset hi
    · exact h.old _ hm
  intro j hj
  obtain ⟨hm,hp⟩ := mem_filter.mp hj
  obtain ⟨ha,hb⟩ := h.money i hi
  obtain ⟨hc,hd⟩ := h.money j hm
  refine ⟨hp.le,?_⟩
  change Bounded _ _ (q.pay j - if (family D).Conflict i j then q.pay i else 0)
  split
  next he =>
    have hpos : 0 < q.pay j - q.pay i := by
      change 0 < q.pay j - (if (family D).Conflict i j then q.pay i else 0) at hp
      rw [ite_eq_left he] at hp
      exact hp
    constructor
    · exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hd.den hb.den)
    · rw [abs_of_pos hpos]
      exact (sub_le_self _ ha).trans ((le_abs_self _).trans hd.mag)
  · rw [sub_zero]
    exact hd

theorem after_good (s : Finset (Choice D)) (n : ℕ) : Good s n (after s n) := by
  induction n with
  | zero =>
    exact ⟨Subset.rfl,fun _ hi => False.elim (List.not_mem_nil hi),le_rfl,
      fun i _ => ⟨D.X.profit_nonneg _,common (List.mem_map_of_mem (D.all _))⟩⟩
  | succ n ih =>
    rw [after,step]
    split
    next h => exact ih.take ((family D).pivot_spec _ h).1
    exact ⟨ih.subset,ih.old,ih.len.trans (Nat.le_succ _),ih.money⟩

end Frame
end Low

end SAP.Runtime
