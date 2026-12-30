/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ColorLift

@[expose] public section

namespace SAP.Contact
open Finset
open scoped Classical
variable {α : Type} {R : α → α → Prop} {s : Finset α} {r : α → ℕ} {k m : ℕ}

theorem OrderWidth.zero (o : OrderWidth R s r 0) : Centered R s 1 (fun _ => 0) := by
  have eq (a) (ha : a ∈ s) (b) (hb : b ∈ s) (h : R a b) : a = b := by
    have le (i) (hi : i ∈ s) (j) (hj : j ∈ s) (e : R i j) : r j ≤ r i := by
      by_contra! h'
      have ne : (earlier R s r j).Nonempty := ⟨i,mem_filter.mpr ⟨hi,e,h'⟩⟩
      exact (card_pos.mpr ne).not_ge (o.bound j hj)
    exact o.inj ha hb (le_antisymm (le _ hb _ ha (o.symm _ ha _ hb h)) (le _ ha _ hb h))
  refine ⟨fun _ _ => Nat.zero_lt_one,?_⟩
  rintro t ht ⟨i,hi⟩ con
  refine ⟨i,hi,fun j hj ne => (ne ?_).elim⟩
  exact (con (· = i) (fun a ha b hb e => by rw [eq _ (ht ha) _ (ht hb) e]) _ hj _ hi).mpr rfl

/-- A cheap deletion for graphs with a bounded-width elimination order.
The loss bound is additive over the recursion depth k. -/
theorem OrderWidth.color (o : OrderWidth R s r k) (X : Instance α) (pos : 0 < m) :
    ∃ (t : Finset α) (c : α → ℕ), t ⊆ s ∧ Centered R t (m^k) c ∧
      (m : ℚ)*(X.value s - X.value t) ≤ k*X.value s := by
  induction k generalizing R with
  | zero => exact ⟨s,fun _ => 0,Subset.rfl,by rw [pow_zero]; exact o.zero,by simp⟩
  | succ k ih =>
    obtain ⟨d,l⟩ := o.levels
    obtain ⟨u,c,us,h,loss⟩ := ih (l.smaller o)
    obtain ⟨t,z,tu,keep,charge⟩ := cheap X u d pos
    refine ⟨t,fun i => (m-1-(d i+z)%m)*(m^k)+c i,tu.trans us,?_,?_⟩
    · rw [pow_succ]
      exact l.lift (c := c) o pos (tu.trans us) keep
        ⟨fun i hi => h.range _ (tu hi),fun v hv => h.center _ (hv.trans tu)⟩
    · push_cast
      linarith only [charge,loss,X.value_mono us]

end SAP.Contact
