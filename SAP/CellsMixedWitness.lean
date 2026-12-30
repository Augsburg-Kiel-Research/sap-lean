/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedClearance

@[expose] public section

/-!
# One-sided witnesses for the exceptional family

A lifetime minimum on one side is witnessed at an input arrival.
Every neighbor active there on that side has its entire inward span
bounded by the witnessed minimum.
-/
namespace SAP.Mixed
open Finset Quantitative.Cutoff
open Tiny (inward inward_fits)

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {D : ι → Bool} {i j : ι} {edge : Bool}

theorem arrival (hm : X.Meet i j) :
    ∃ a : ι, X.Active i (X.start a) ∧ X.Active j (X.start a) := by
  rcases le_total (X.start i) (X.start j) with h|h
  · exact ⟨j,⟨h,hm.2⟩,X.active_start _⟩
  · exact ⟨i,X.active_start _,h,hm.1⟩

theorem edge_witness (P : Classes ι) (rows : Answer ι) (edge : Bool) (hi : i ∈ P.near) :
    ∃ a : ι, P.X.Active i (P.X.start a) ∧
      ∀ l, P.X.Active l (P.X.start a) → edgeMin P rows edge l ≤ edgeMin P rows edge i := by
  rcases attained P rows edge i with h|⟨j,hj,hm,hs,h⟩
  · obtain ⟨j,hj,he⟩ := P.witness hi
    obtain ⟨hj,hm⟩ := mem_filter.mp hj
    obtain ⟨a,ha,hb⟩ := arrival (X := P.X) hm
    rw [h,← he]
    exact ⟨a,ha,fun l hl => (at_room P rows edge l).trans (P.minimum
      (mem_filter.mpr ⟨hj,P.X.meet_of_active hl hb⟩))⟩
  · obtain ⟨a,ha,hb⟩ := arrival (X := P.X) hm
    rw [h]
    exact ⟨a,ha,fun l hl => at_controller P rows hj (P.X.meet_of_active hl hb) hs⟩

variable [LinearOrder ι] (X : Instance ι) (k : ℕ) (s : Finset ι) (hy : X.Fits s y)
    (hd : Position.Sides (classes X k s) y D)
    (hi : i ∈ exceptional (classes X k s) (pushed X k s y) D edge)

include hy hd hi in
theorem exceptional_witness :
    (σ:ℝ) * (inward X y edge i + X.height i) < X.height i ∧
    ∃ a : ι, X.Active i (X.start a) ∧
      ∀ j ∈ (classes X k s).near, D j = edge → X.Active j (X.start a) →
        σ * X.height j < X.height i := by
  let P := classes X k s
  let rows := pushed X k s y
  have hn : i ∈ P.near := (mem_filter.mp (mem_filter.mp hi).1).1
  have he : D i = edge := (mem_filter.mp hi).2.1
  have h₀ : 0 ≤ σ := (Rat.cast_nonneg (K := ℝ)).mp (cast_σ.symm ▸ Quantitative.sigma_pos.le)
  have hc := edge_clearance X k s hy hd hn
  rw [he] at hc
  have hw : X.height i ≤ edgeMin P rows edge i := by
    apply (Rat.cast_le (K := ℝ)).mp
    exact (le_add_of_nonneg_left ((inward_fits hy edge).bottom _ (Position.sub_near P hn))).trans hc
  have hb : σ * edgeMin P rows edge i < X.height i :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right sigma_bound ((X.pos i).le.trans hw))
      (exceptional_test P rows hi)
  constructor
  · exact (mul_le_mul_of_nonneg_left hc (Rat.cast_nonneg.mpr h₀)).trans_lt
      (by rw [← Rat.cast_mul]; exact Rat.cast_lt.mpr hb)
  obtain ⟨a,ha,hh⟩ := edge_witness P rows edge hn
  refine ⟨a,ha,?_⟩
  intro j hj hj' ha'
  have hu := edge_clearance X k s hy hd hj
  rw [hj'] at hu
  have hle : X.height j ≤ edgeMin P rows edge j := (Rat.cast_le (K := ℝ)).mp
    ((le_add_of_nonneg_left ((inward_fits hy edge).bottom _ (Position.sub_near P hj))).trans hu)
  exact (mul_le_mul_of_nonneg_left (hle.trans (hh j ha')) h₀).trans_lt hb

end SAP.Mixed
