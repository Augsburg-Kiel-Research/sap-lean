/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerData
public import SAP.Volume

@[expose] public section

/-! A group covering a complete tall lifetime competes with the tall task and its partner. -/
namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

theorem partner_volume (hA : A ∈ Q.H) (hg : Q.r A ≤ g)
    (hu : u ⊆ Q.S) (ht : ∀ i ∈ u, ∀ z, Q.X.Active A z → Q.X.Active i z) :
    u.sum Q.X.height ≤ (1/2^39)*g := by
  obtain ⟨j,hj,hm,hh⟩ := partnerH hA
  let z := max (Q.X.start A) (Q.X.start j)
  have ha : Q.X.Active A z := ⟨le_max_left _ _,max_lt (Q.X.valid _) hm.1⟩
  have hb : Q.X.Active j z := ⟨le_max_right _ _,max_lt hm.2 (Q.X.valid _)⟩
  let v := insert A (insert j u)
  have sub : v ⊆ Q.P.s := insert_subset (propsH hA).2.1
    (insert_subset (propsJ hj).2.2 (fun _ hi => (propsS (hu hi)).2.2.1))
  have hv : ∀ i ∈ v, Q.X.Active i z := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ha
    rcases mem_insert.mp hi with rfl|hi
    · exact hb
    exact ht _ hi _ ha
  have h := slot_volume Q.hy sub hv Q.X.cap_pos.le (bottom := 0)
    (fun _ hi => Q.hy.bottom _ (sub hi))
    (fun _ hi => by rw [zero_add]; exact Q.hy.top _ (sub hi))
  have ho : j ∉ u := fun hj' => Outer.not_joint (propsS (hu hj')).1 (propsJ hj).1
  have hn : A ∉ insert j u := by
    intro he
    have H : A ∈ Q.P.near := by
      rcases mem_insert.mp he with he|he
      · rw [he]; exact (propsJ hj).2.1
      · exact (propsS (hu he)).2.1
    exact Classes.distinct (mem_filter.mp (mem_filter.mp H).1).1 (propsH hA).1 rfl
  change v.sum Q.X.height ≤ Q.X.capacity at h
  rw [show v = insert A (insert j u) by rfl,sum_insert hn,sum_insert ho] at h
  change Q.X.capacity - Q.X.height A ≤ g at hg
  change (1-1/2^39)*(Q.X.capacity-Q.X.height A) ≤ Q.X.height j at hh
  linarith only [h,hh,hg]

end SAP.Quantitative.Owner.Data
