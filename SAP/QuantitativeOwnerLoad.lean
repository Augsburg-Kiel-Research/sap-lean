/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerProbes

@[expose] public section

/-!
Splitting active requests by which side of a common cut witnesses their minimum.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {z w : ℚ} {u : Finset ι}

theorem left_load (hz : 0 ≤ z) (hu : u ⊆ Q.S) (ht : ∀ i ∈ u, L.atTime i t)
    (hp : ∀ i ∈ u, ∃ p ≤ t, L.atTime i p ∧ Q.Probe L p z) :
    u.sum Q.X.height ≤ z := by
  rcases u.eq_empty_or_nonempty with rfl|h
  · simpa using hz
  have hh (i : ι) : ∃ p, i ∈ u → p ≤ t ∧ L.atTime i p ∧ Q.Probe L p z := by
    by_cases hi : i ∈ u
    · obtain ⟨p,hp⟩ := hp i hi
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => (hi h).elim⟩
  obtain ⟨p,hh⟩ := Classical.skolem.mp hh
  obtain ⟨i,hi,he⟩ := u.exists_max_image p h
  exact (hh _ hi).2.2 _ hu
    (fun j hj => (hh _ hj).2.1.interval (ht _ hj) (he _ hj) (hh _ hi).1)

theorem split_load (hz : 0 ≤ z) (hw : 0 ≤ w) (hu : u ⊆ Q.S) (ht : ∀ i ∈ u, L.atTime i t)
    (hp : ∀ i ∈ u, (∃ p ≤ t, L.atTime i p ∧ Q.Probe L p z) ∨
      ∃ p ≥ t, L.atTime i p ∧ Q.Probe L p w) : u.sum Q.X.height ≤ z+w := by
  let f := fun i => ∃ p ≤ t, L.atTime i p ∧ Q.Probe L p z
  rw [← sum_filter_add_sum_filter_not u f Q.X.height]
  apply add_le_add
  · exact left_load hz ((filter_subset _ _).trans hu)
      (fun _ hi => ht _ (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  apply left_load hw ((filter_subset _ _).trans hu)
    (fun _ hi => (ht _ (mem_filter.mp hi).1).flip)
  intro j hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  obtain ⟨p,he,hj,hp⟩ := (hp j hj).resolve_left hn
  exact ⟨-p,neg_le_neg he,hj.flip,hp.flip⟩

theorem M_load (L : Line Q.X) (hz : 0 < z) {v : ℚ} (hu : u ⊆ Q.S)
    (ht : ∀ i ∈ u, Q.X.Active i v) (hf : F ⊆ Q.floor) (hs : ∀ i ∈ u, Q.M F i ≤ z) :
    u.sum Q.X.height ≤ 2*z := by
  obtain ⟨t,ht⟩ := L.slot ht
  rw [two_mul]
  apply split_load hz.le hz.le hu ht
  intro i hi
  obtain ⟨p,hm,hp⟩ := M_probe L (hu hi) hf
  rcases le_total p t with he|he
  · exact .inl ⟨p,he,hm,hp.increase (hs i hi)⟩
  exact .inr ⟨p,he,hm,hp.increase (hs i hi)⟩

end Data
end
end SAP.Quantitative.Owner
