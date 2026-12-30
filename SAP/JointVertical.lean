/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointPaid

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Dissection
namespace Screen
open scoped Classical
variable {α : Type} {i j : α} (B : Screen α)
    (iso : Finset (Segment α)) (x : ℚ) (v : Span)
def avoids := ∀ i T, (Sum.inr (i,T) : Segment α) ∈ iso →
    x ∈ T → ¬v.Has (B.ctr i)

structure Hit (i : α) : Prop where
  small : i ∈ B.small
  paid : B.pay i ⊆ iso
  live : (B.time i).Has x
  crossed : v.Has (B.ctr i)

variable {B iso x v}

theorem Hit.endpoint (a : B.Hit iso x v i) (h : B.big i j)
    (hj : (B.time j).Has x) (safe : B.avoids iso x v) {y : ℚ}
    (hy : y = (B.time i).lo ∨ y = (B.time i).hi) : ¬(B.time j).Has y := by
  classical
  intro he
  have hi : (B.time i).Has y := by
    rcases hy with rfl|rfl
    · exact (B.time i).left
    · exact (B.time i).right
  have busy : B.busy i y := ⟨hi,j,h,he⟩
  have hm : B.horizontal i y ∈ B.endpoint i y := by simp [Screen.endpoint,busy]
  have pay : B.horizontal i y ∈ B.pay i := by
    apply mem_insert_of_mem
    apply mem_union_left
    rcases hy with rfl | rfl
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  exact safe _ _ (a.paid pay) (B.across h hi he a.live hj) a.crossed

theorem Hit.avoid (safe : B.avoids iso x v)
    (a : B.Hit iso x v i) (b : B.Hit iso x v j) : ¬B.related i j := by
  intro hij'
  have hij : B.big i j := ⟨a.small,b.small,hij'⟩
  have H := Span.endpoint_or_contains a.live b.live
    (a.endpoint hij b.live safe (.inl rfl)) (a.endpoint hij b.live safe (.inr rfl))
  obtain ⟨u,hu⟩ : ∃ u, B.z u i ≤ B.z u j := by
    rcases le_total (B.ctr i) (B.ctr j) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,neg_le_neg h⟩
  have hi : i ∈ B.eligible u j := mem_filter.mpr ⟨a.small,hij,⟨H.1.le,H.2.le⟩,hu⟩
  have hn : (B.eligible u j).Nonempty := ⟨i,hi⟩
  let k := B.owner u j hn
  obtain ⟨⟨hk,hc,hle⟩,hmax⟩ := B.owner_spec hn
  have cut : v.Has (B.ctr k) := by
    have low := hmax i hi
    have aux (c : Bool) (x y z : ℚ) (hx : v.Has x) (hz : v.Has z)
        (h₁ : (if c then x else -x) ≤ (if c then y else -y))
        (h₂ : (if c then y else -y) ≤ (if c then z else -z)) : v.Has y := by
      cases c
      · exact ⟨hz.1.trans (neg_le_neg_iff.mp h₂),(neg_le_neg_iff.mp h₁).trans hx.2⟩
      · exact ⟨hx.1.trans h₁,h₂.trans hz.2⟩
    exact aux u _ _ _ a.crossed b.crossed low hle
  have paid : B.horizontal k (B.time j).lo ∈ B.pay j := by
    have pay : B.horizontal k (B.time j).lo ∈ B.nested u j := by simp [nested,hn,k]
    apply mem_insert_of_mem
    apply mem_union_right
    cases u
    · exact mem_union_left _ pay
    · exact mem_union_right _ pay
  exact safe _ _ (b.paid paid)
    (B.across hk (hc.inside (B.time j).left) (B.time j).left (hc.inside b.live) b.live) cut

end Screen
end SAP.Joint
