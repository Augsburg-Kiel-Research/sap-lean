/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Classes

@[expose] public section

/-! A single side for the entire lifetime, and a slot certifying the size
bound for all simultaneous neighbors of a tall task. -/
namespace SAP.Classes
open Finset
variable {ι : Type} {P : Classes ι} {y : ι → ℝ} {i j : ι}

theorem mem_tall (h : j ∈ P.H) : j ∈ P.s ∧ P.residual j ≤ P.r := mem_filter.mp h
theorem mem_rest (h : i ∈ P.rest) : i ∈ P.s ∧ P.r < P.residual i :=
  ⟨(mem_filter.mp h).1,lt_of_not_ge (mem_filter.mp h).2⟩

theorem distinct (hi : i ∈ P.rest) (hj : j ∈ P.H) : i ≠ j := by
  rintro rfl
  exact (mem_rest hi).2.not_ge (mem_tall hj).2

theorem tall_separated (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hi : i ∈ P.H) (hj : j ∈ P.H) (hn : i ≠ j) : ¬P.X.Meet i j := by
  intro hm
  obtain ⟨hi',hu⟩ := mem_tall hi
  obtain ⟨hj',hv⟩ := mem_tall hj
  unfold residual at hu hv
  linarith [hy.pair hi' hj' hn hm]

theorem medium_separated (hy : P.X.Fits P.s y) (hr : P.r < P.d)
    (hi : i ∈ P.M) (hj : j ∈ P.H) : ¬P.X.Meet i j := by
  intro hm
  obtain ⟨hi',hd⟩ := mem_filter.mp hi
  obtain ⟨hj',hu⟩ := mem_tall hj
  unfold residual at hu
  linarith [hy.pair (mem_rest hi').1 hj' (distinct hi' hj) hm]

theorem room_bounds (hy : P.X.Fits P.s y) (hi : i ∈ P.near) :
    P.X.height i ≤ P.room i ∧ P.room i ≤ P.r := by
  obtain ⟨j,hj,e⟩ := P.witness hi
  obtain ⟨ht,hm⟩ := mem_filter.mp hj
  have hr : i ∈ P.rest := (mem_filter.mp (mem_filter.mp hi).1).1
  rw [← e]
  exact ⟨le_sub_iff_add_le.mpr (hy.pair (mem_rest hr).1 (mem_tall ht).1 (distinct hr ht) hm),
    (mem_tall ht).2⟩

/-- Distances to the outer edges of the two residual intervals. -/
noncomputable def lower (P : Classes ι) (y : ι → ℝ) (i : ι) := y i + P.X.height i
noncomputable def upper (P : Classes ι) (y : ι → ℝ) (i : ι) := (P.X.capacity:ℝ) - y i

theorem neighbor_side (hy : P.X.Fits P.s y) (hi : i ∈ P.near) (hj : j ∈ P.marks i) :
    P.lower y i ≤ (P.residual j:ℝ) ∨ P.upper y i ≤ (P.residual j:ℝ) := by
  obtain ⟨ht,hm⟩ := mem_filter.mp hj
  have hr : i ∈ P.rest := (mem_filter.mp (mem_filter.mp hi).1).1
  have hjs := (mem_tall ht).1
  unfold lower upper residual
  rw [Rat.cast_sub]
  rcases hy.sep _ (mem_rest hr).1 _ hjs (distinct hr ht) hm with h | h
  · left; linarith [hy.top j hjs]
  · right; linarith [hy.bottom j hjs]

theorem fixed_side (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (hi : i ∈ P.near) :
    (P.lower y i ≤ (P.room i:ℝ) ∧ ∀ j ∈ P.marks i, P.lower y i ≤ y j) ∨
    (P.upper y i ≤ (P.room i:ℝ) ∧ ∀ j ∈ P.marks i, y j + P.X.height j ≤ y i) := by
  have hir : i ∈ P.rest := (mem_filter.mp (mem_filter.mp hi).1).1
  obtain ⟨k,hk,hmin⟩ := P.witness hi
  have side := neighbor_side hy hi hk
  rw [hmin] at side
  have hc : 2*(P.r:ℝ) < P.X.capacity := by exact_mod_cast hr
  have hroom := (Rat.cast_le (K := ℝ)).mpr (room_bounds hy hi).2
  have sep (j : ι) (hj : j ∈ P.marks i) :=
    hy.sep _ (mem_rest hir).1 j (mem_tall (mem_filter.mp hj).1).1
      (distinct hir (mem_filter.mp hj).1) (mem_filter.mp hj).2
  have tall (j : ι) (hj : j ∈ P.marks i) :
      (P.X.capacity:ℝ) - P.X.height j ≤ (P.r:ℝ) := by
    exact_mod_cast (mem_tall (mem_filter.mp hj).1).2
  rcases side with h | h
  · refine Or.inl ⟨h,fun j hj => (sep j hj).resolve_right ?_⟩
    unfold lower at h
    linarith [tall j hj,hy.bottom j (mem_tall (mem_filter.mp hj).1).1,P.X.height_pos i]
  · refine Or.inr ⟨h,fun j hj => (sep j hj).resolve_left ?_⟩
    unfold upper at h
    linarith [tall j hj,hy.top j (mem_tall (mem_filter.mp hj).1).1,P.X.height_pos i]

theorem witness_slot (hy : P.X.Fits P.s y) (hτ : 0 < P.τ) (hi : i ∈ P.J) :
    ∃ t : ℚ, P.X.Active i t ∧ P.room i < P.X.height i / P.τ ∧
      ∀ j ∈ P.rest, P.X.Active j t → P.X.height j ≤ P.room i := by
  obtain ⟨hn,hb⟩ := mem_filter.mp hi
  obtain ⟨k,hk,hmin⟩ := P.witness hn
  obtain ⟨ht,hm⟩ := mem_filter.mp hk
  obtain ⟨t,hi',hk'⟩ := P.X.meet_iff.mp hm
  refine ⟨t,hi',(lt_div_iff₀ hτ).mpr (by rwa [mul_comm]),?_⟩
  intro j hj hj'
  rw [← hmin]
  exact le_sub_iff_add_le.mpr <| hy.pair (mem_rest hj).1 (mem_tall ht).1 (distinct hj ht)
    (P.X.meet_of_active hj' hk')

end SAP.Classes
