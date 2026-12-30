/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsFull

@[expose] public section

/-! The second algorithm also collects all short exceptional neighbors in
the transport comparison. This only changes the comparison assignment.
No new shift, address, or assignment trial is needed. -/
namespace SAP.Quantitative.Cutoff
open Finset

def shortCutoff : ℚ := (1/2:ℚ)^3701

theorem short_limit : shortCutoff ≤ 1/2^2000 := by
  rw [← one_pow (M := ℚ) 2000,← div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 2000 ≤ 3701)

variable {ι : Type} (P : Classes ι) [DecidableEq ι]

def shortNames := P.J.filter fun i => P.X.height i < shortCutoff * P.room i
noncomputable def short := 3 * (P.X.value (shortNames P):ℝ) / P.X.value P.s

def promoted : Classes ι := {P with τ := 1/2^2000}

theorem promoted_neighbor {y : ι → ℝ} (hy : P.X.Fits P.s y) (ht : P.τ = σ) :
    P.X.value P.S + P.X.value (shortNames P) ≤ P.X.value (promoted P).S := by
  have hd : Disjoint P.S (shortNames P) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_filter.mp hi).2 (mem_filter.mp (mem_filter.mp hj).1).2
  have hs : P.S ∪ shortNames P ⊆ (promoted P).S := by
    intro i hi
    have hu (h : i ∈ P.near) : 0 ≤ P.room i := (P.X.pos i).le.trans (Classes.room_bounds hy h).1
    rcases mem_union.mp hi with h|h
    · obtain ⟨hn,hs⟩ := mem_filter.mp h
      rw [ht] at hs
      exact mem_filter.mpr ⟨hn,not_lt.mpr ((le_of_not_gt hs).trans
        (mul_le_mul_of_nonneg_right sigma_bound (hu hn)))⟩
    · obtain ⟨hj,hs⟩ := mem_filter.mp h
      have hn := (mem_filter.mp hj).1
      exact mem_filter.mpr ⟨hn,not_lt.mpr (hs.le.trans
        (mul_le_mul_of_nonneg_right short_limit (hu hn)))⟩
  have hv := P.X.value_mono hs
  rw [Instance.value,sum_union hd] at hv
  exact hv

theorem promoted_B {y : ι → ℝ} (hy : P.X.Fits P.s y) (ht : P.τ = σ)
    (hp : 0 < P.X.value P.s) :
    (P.mass hp).B + short P ≤ ((promoted P).mass hp).B := by
  have hn := Rat.cast_le (K := ℝ) |>.mpr (promoted_neighbor P hy ht)
  rw [Rat.cast_add] at hn
  have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (by norm_num : (0:ℝ) ≤ 3)) (Rat.cast_pos (K := ℝ) |>.mpr hp).le
  rw [mul_add,add_div] at hv
  change _ + 3 * (P.X.value (shortNames P):ℝ) / P.X.value P.s ≤ _
  rw [Mass.B,Mass.B,add_assoc]
  exact add_le_add_right hv _

variable [Fintype ι] (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s)

include h hs in
theorem short_score (hp : 0 < X.value s) :
    let Q := classes X k s
    Covers X s (secondOutputs X k ids hn all) ((Q.mass hp).B + short Q) := by
  obtain ⟨b,hb,hv⟩ := second_score_at X k ids hn all (1/2^2000) le_rfl s h hs hp
  obtain ⟨y,hy⟩ := hs
  refine ⟨b,hb,le_trans ?_ hv⟩
  exact mul_le_mul_of_nonneg_right (sub_le_sub
    (promoted_B (classes X k s) hy rfl hp) le_rfl) (Rat.cast_pos.mpr hp).le

include h hs in
theorem short_bound (hp : 0 < X.value s) (hnr : ((classes X k s).mass hp).Near)
    (low : ∀ t, Covers X s (secondOutputs X k ids hn all) t → t ≤ 2+b) :
    short (classes X k s) ≤ 3*b := by
  have hv := low _ (short_score X k ids hn all s h hs hp)
  linarith only [hv,hnr.b_low]

end SAP.Quantitative.Cutoff
