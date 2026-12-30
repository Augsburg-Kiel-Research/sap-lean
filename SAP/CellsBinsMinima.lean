/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsImage

@[expose] public section

/-! Lifetime scales for a remaining task with a retained neighbor. Empty minima are capped at the minimum slot slack. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def live (i : ι) := Price.live Q.P Q.H i
def pairs (i : ι) := ((Q.live i) ×ˢ Q.F).filter fun z => Q.Common i z.1 z.2
def scalars (i : ι) := ((Q.live i).image Q.r) ∪
  ((Q.pairs i).image fun z => Q.r z.1 - Q.X.height z.2)
def first (i : ι) := if h : (Q.scalars i).Nonempty then (Q.scalars i).min' h else Q.P.r
def bands (i : ι) := insert (Q.first i) ((Q.live i).image Q.band)
def base (i : ι) := (Q.bands i).min' (insert_nonempty _ _)
def caps (i : ι) := insert (Q.first i) ((Q.live i).image Q.v)
def cap (i : ι) := (Q.caps i).min' (insert_nonempty _ _)
def Qualifies (i j : ι) := Q.Sees i j ∧ (1-θ)*Q.base i ≤ Q.h j
def blockers (i : ι) := insert (Q.first i) ((Q.F.filter (Q.Qualifies i)).image Q.u)
def block (i : ι) := (Q.blockers i).min' (insert_nonempty _ _)
def scale (i : ι) := max (Q.cap i) (Q.block i)

def Near (i : ι) := i ∈ Q.S ∧ (Q.live i).Nonempty

variable {Q} {A i j : ι}
theorem alive : A ∈ Q.live i ↔ Q.Touch i A := by
  constructor
  · intro h
    obtain ⟨hl,ht⟩ := mem_inter.mp h
    exact ⟨ht,(mem_filter.mp hl).2⟩
  · intro h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(propsH h.1).1,h.2⟩,h.1⟩

theorem scalar_tall (h : Q.Touch i A) : Q.r A ∈ Q.scalars i :=
  mem_union_left _ (mem_image_of_mem Q.r (alive.mpr h))

theorem scalar_pair (h : Q.Common i A j) : Q.r A - Q.X.height j ∈ Q.scalars i :=
  mem_union_right _ (mem_image.mpr ⟨(A,j),mem_filter.mpr
    ⟨mem_product.mpr ⟨alive.mpr h.1,h.2.1.1⟩,h⟩,rfl⟩)

theorem first_le {v : ℚ} (hv : v ∈ Q.scalars i) : Q.first i ≤ v := by
  rw [first,dite_eq_left (show (Q.scalars i).Nonempty from ⟨_,hv⟩)]
  exact min'_le _ _ hv

theorem first_witness (hi : Q.Near i) :
    (∃ A, Q.Touch i A ∧ Q.r A = Q.first i) ∨
    (∃ A j, Q.Common i A j ∧ Q.r A - Q.X.height j = Q.first i) := by
  obtain ⟨A,hA⟩ := hi.2
  have hn : (Q.scalars i).Nonempty := ⟨_,scalar_tall (alive.mp hA)⟩
  have h : Q.first i ∈ Q.scalars i := by rw [first,dite_eq_left hn]; exact min'_mem _ _
  rcases mem_union.mp h with h|h
  · obtain ⟨A,hA,e⟩ := mem_image.mp h
    exact .inl ⟨A,alive.mp hA,e⟩
  obtain ⟨⟨A,j⟩,hp,e⟩ := mem_image.mp h
  exact .inr ⟨A,j,(mem_filter.mp hp).2,e⟩

theorem first_lower (hi : Q.Near i) : Q.z i ≤ Q.first i := by
  rcases first_witness hi with ⟨A,hA,e⟩|⟨A,j,h,e⟩
  · rw [←e]; exact hA.total hi.1
  rw [←e,Rat.cast_sub]
  exact h.total hi.1

theorem base_le (h : Q.Touch i A) : Q.base i ≤ Q.band A :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem Q.band (alive.mpr h)))

theorem cap_le (h : Q.Touch i A) : Q.cap i ≤ Q.v A :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem Q.v (alive.mpr h)))

theorem block_le (h : Q.Qualifies i j) : Q.block i ≤ Q.u j := by
  apply min'_le
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨h.1.1,h⟩,rfl⟩

theorem base_first (Q : View ι) (i : ι) : Q.base i ≤ Q.first i :=
  min'_le _ _ (mem_insert_self _ _)
theorem cap_first (Q : View ι) (i : ι) : Q.cap i ≤ Q.first i :=
  min'_le _ _ (mem_insert_self _ _)
theorem block_first (Q : View ι) (i : ι) : Q.block i ≤ Q.first i :=
  min'_le _ _ (mem_insert_self _ _)
theorem scale_first (Q : View ι) (i : ι) : Q.scale i ≤ Q.first i :=
  max_le (Q.cap_first i) (Q.block_first i)

theorem base_witness (Q : View ι) (i : ι) : Q.base i = Q.first i ∨
    ∃ A, Q.Touch i A ∧ Q.band A = Q.base i := by
  rcases mem_insert.mp (min'_mem (Q.bands i) (insert_nonempty _ _)) with h|h
  · exact .inl h
  obtain ⟨A,hA,e⟩ := mem_image.mp h
  exact .inr ⟨A,alive.mp hA,e⟩

theorem cap_witness (Q : View ι) (i : ι) : Q.cap i = Q.first i ∨
    ∃ A, Q.Touch i A ∧ Q.v A = Q.cap i := by
  rcases mem_insert.mp (min'_mem (Q.caps i) (insert_nonempty _ _)) with h|h
  · exact .inl h
  obtain ⟨A,hA,e⟩ := mem_image.mp h
  exact .inr ⟨A,alive.mp hA,e⟩

theorem block_witness (Q : View ι) (i : ι) : Q.block i = Q.first i ∨
    ∃ j, Q.Qualifies i j ∧ Q.u j = Q.block i := by
  rcases mem_insert.mp (min'_mem (Q.blockers i) (insert_nonempty _ _)) with h|h
  · exact .inl h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  exact .inr ⟨j,(mem_filter.mp hj).2,e⟩

theorem base_lower (hi : Q.Near i) : small*Q.first i ≤ Q.base i := by
  rcases Q.base_witness i with h|⟨A,hA,e⟩
  · rw [h]
    have hz := ((elevated hi.1).1.le.trans (elevated hi.1).2.1).trans (first_lower hi)
    exact mul_le_of_le_one_left hz (by norm_num [small])
  rw [←e]
  exact (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (first_le (scalar_tall hA)))
    (by norm_num [small] : 0 ≤ small)).trans (band_bounds hA.1).1

end View
end
end SAP.Quantitative.Saturation
