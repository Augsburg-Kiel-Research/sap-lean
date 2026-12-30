/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointScreen

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Dissection
namespace Screen
open scoped Classical
variable {α : Type} (B : Screen α) {p q : α} {T : Set ℚ}

theorem self (i : α) : Sum.inl i ∈ B.pay i := mem_insert_self ..

noncomputable def collection (t : Finset α) := Payments.segments t B.pay

theorem paid_bar {t : Finset α}
    (h : Sum.inl p ∈ B.collection t) : p ∈ t := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
  rcases mem_insert.mp he with he | he
  · exact Sum.inl.inj he ▸ hi
  simp only [endpoint,nested,horizontal,mem_union] at he
  split_ifs at he <;> simp at he

theorem paid_endpoint {x : ℚ} (h : Sum.inr (p,T) ∈ B.endpoint q x) :
    ∃ z, B.busy p z ∧ T = Span.component (B.busy p) z := by
  unfold endpoint at h
  split at h
  next hb =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (mem_singleton.mp h))
    exact ⟨x,hb,rfl⟩
  next => simp at h

theorem paid_nested {up : Bool} (h : Sum.inr (p,T) ∈ B.nested up q) :
    ∃ z, B.busy p z ∧ T = Span.component (B.busy p) z := by
  unfold nested at h
  split at h
  next hn =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (mem_singleton.mp h))
    obtain ⟨hk,hc,_⟩ := (B.owner_spec hn).1
    exact ⟨_,⟨hc.inside (B.time q).left,q,hk,(B.time q).left⟩,rfl⟩
  next => simp at h

theorem paid_fragment {t : Finset α}
    (h : Sum.inr (p,T) ∈ B.collection t) :
    ∃ z, B.busy p z ∧ T = Span.component (B.busy p) z := by
  obtain ⟨i,_,he⟩ := mem_biUnion.mp h
  rcases mem_insert.mp he with e|e
  · contradiction
  rcases mem_union.mp e with hv|hv
  · exact (mem_union.mp hv).elim (fun h => B.paid_endpoint h) (fun h => B.paid_endpoint h)
  · exact (mem_union.mp hv).elim (fun h => B.paid_nested h) (fun h => B.paid_nested h)

theorem paid_closed {t : Finset α}
    (h : Sum.inr (p,T) ∈ B.collection t) :
    ∃ v : Span, ∀ x, x ∈ T ↔ v.Has x := by
  obtain ⟨_,hb,rfl⟩ := B.paid_fragment h
  exact B.fragment hb

theorem paid_busy {t : Finset α} {x : ℚ}
    (h : Sum.inr (p,T) ∈ B.collection t) (hx : x ∈ T) : B.busy p x := by
  obtain ⟨_,_,rfl⟩ := B.paid_fragment h
  exact Span.covered hx

end Screen
end SAP.Joint
