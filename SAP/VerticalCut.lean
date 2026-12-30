/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Charges

@[expose] public section

/-! No vertical side avoiding the isolated fragments can traverse two
surviving bodies on the same side whose heights differ by a factor A. -/
namespace SAP.Dissection.Bands
open Finset
variable {α : Type} {B : Bands α} {i j : α} {x : ℚ}

structure Geometry (B : Bands α) : Prop where
  pos : 0 < B.τ
  unit : B.τ ≤ 1
  height : ∀ i ∈ B.small, 0 < B.h i
  floor : ∀ i ∈ B.small, B.h i ≤ 2*B.ctr i
  band : ∀ i ∈ B.small, B.τ * (B.ctr i + B.h i/2) ≤ B.h i

theorem Geometry.order (g : B.Geometry) (h : B.big i j) :
    2 * B.ctr i < B.h j := by
  have ht := g.pos
  have ht2 : 0 < B.τ^2 := by positivity
  have ha := h.2.2.2
  rw [A,div_mul_eq_mul_div,(div_le_iff₀ ht2)] at ha
  have hi := g.height i h.1
  have hj := g.height j h.2.1
  have hb : B.τ * B.ctr i < B.h i := by
    linarith [g.band i h.1,mul_pos ht hi]
  apply lt_of_mul_lt_mul_left _ ht.le
  have htj : B.h j * B.τ^2 ≤ B.h j * B.τ :=
    mul_le_mul_of_nonneg_left (by nlinarith [g.unit]) hj.le
  linarith

variable (B) (iso : Finset (Segment α)) (edge : Bool) (x : ℚ) (v : Span)

def avoids := ∀ i T, (Sum.inr (i,T) : Segment α) ∈ iso → B.side i = edge →
    x ∈ T → ¬v.Has (B.ctr i)

structure Hit (i : α) : Prop where
  small : i ∈ B.small
  same : B.side i = edge
  paid : B.pay i ⊆ iso
  live : (B.time i).Has x
  crossed : v.Has (B.ctr i)

variable {B iso edge x v}

theorem Hit.endpoint (a : B.Hit iso edge x v i) (h : B.big i j)
    (hj : (B.time j).Has x) (safe : B.avoids iso edge x v) {y : ℚ}
    (hy : y = (B.time i).lo ∨ y = (B.time i).hi) : ¬(B.time j).Has y := by
  classical
  intro he
  have hi : (B.time i).Has y := by
    rcases hy with rfl|rfl
    · exact (B.time i).left
    · exact (B.time i).right
  have busy : B.busy i y := ⟨hi,j,h,he⟩
  have hm : B.horizontal i y ∈ B.endpoint i y := by simp [Bands.endpoint,busy]
  have pay : B.horizontal i y ∈ B.pay i := by
    apply mem_insert_of_mem
    apply mem_union_left
    rcases hy with rfl | rfl
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  exact safe _ _ (a.paid pay) a.same (B.across h hi he a.live hj) a.crossed

theorem comparable (g : B.Geometry) (safe : B.avoids iso edge x v)
    (a : B.Hit iso edge x v i) (b : B.Hit iso edge x v j) :
    B.h j < B.A * B.h i := by
  classical
  by_contra! h
  have hij : B.big i j := ⟨a.small,b.small,a.same.trans b.same.symm,h⟩
  have H := Span.endpoint_or_contains a.live b.live
    (a.endpoint hij b.live safe (.inl rfl)) (a.endpoint hij b.live safe (.inr rfl))
  have hi : i ∈ B.eligible j := mem_filter.mpr ⟨a.small,hij,H.1.le,H.2.le⟩
  have hn : (B.eligible j).Nonempty := ⟨i,hi⟩
  let k := B.owner j hn
  obtain ⟨⟨hk,hc⟩,hmax⟩ := B.owner_spec hn
  have hc' : B.ctr k ≤ B.ctr j := by
    unfold k
    linarith [g.order hk,g.floor j b.small]
  have cut : v.Has (B.ctr k) :=
    ⟨a.crossed.1.trans (hmax _ hi),hc'.trans b.crossed.2⟩
  have paid : B.horizontal k (B.time j).lo ∈ B.pay j := by
    apply mem_insert_of_mem
    apply mem_union_right
    simp [nested,hn,k]
  exact safe _ _ (b.paid paid) (hk.2.2.1.trans b.same)
    (B.across hk (hc.inside (B.time j).left) (B.time j).left (hc.inside b.live) b.live) cut

end SAP.Dissection.Bands
