/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimCuts

@[expose] public section

/-!
# Reduction to a single simultaneous family

Given a menu of sound local solutions for a simultaneous family,
all time decompositions, shifts, trimming, stacking and row searches
are internal to the resulting low-tall comparison.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows
attribute [local irreducible] unknownMenu firstOutputs Tile.solve

variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (k : ℕ)
    (s : Finset ι) (y : ι → ℝ) {m : ℕ} (T : Cells.Schedule X m)
    (ts : List (Tile ι))

def lowMenu := Tile.solve X ts (Tile.ends X).card :: unknownMenu X k T

theorem low_valid (hv : ∀ t ∈ ts, Tile.Sound X t) :
    ∀ a ∈ lowMenu X k T ts, X.Valid a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Tile.solve_valid hv _
  · exact unknown_valid _ _ _ a ha

theorem density_of_tiles (hp : 0 < X.value s)
    (hr : Flush X (pushed X k s y))
    (hl : 2-E ≤ 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ))
    (hv : ∀ t ∈ ts, Tile.Sound X t)
    (hs : Trim.Serves X (pushed X k s y) (middleSmall X k s y) ts)
    (low : 3/(X.value s:ℝ)*(X.value (Tile.solve X ts (Tile.ends X).card).tasks:ℝ) ≤ 2+b) :
    Density X k s y := by
  intro z hz
  have hw : 0 ≤ 3/(X.value s:ℝ) := div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)
  have he : Trim.Serves X (pushed X k s y) z ts := by
    intro l hl r hr h u hu
    exact hs l hl r hr h u (hu.trans (filter_subset_filter _ hz.subset))
  have sub : z ⊆ smallInput X k :=
    hz.subset.trans ((filter_subset _ _).trans (small_sub X k s))
  have hm := Shifts.list_marks X (smallInput X k) (times_sorted X (smallInput X k) (pushed X k s y))
  refine he.spread hv hr hw hl low (hm.restrict sub) ?_
  intro i hi
  exact ⟨(mark_iff X _ _ i).mpr (hz.marked _ hi),
    (mark_bound X _ _ i).trans (Nat.mul_le_mul_left 2 (hz.short _ hi))⟩

theorem low_surplus (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (hv : ∀ t ∈ ts, Tile.Sound X t)
    (hs : Trim.Serves X (pushed X k s y) (middleSmall X k s y) ts) :
    ∃ score, Covers X s (lowMenu X k T ts ++ firstOutputs X k ids hi all) score ∧
      2+b < score := by
  by_contra! low
  have h₁ : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b := by
    rintro a ⟨c,hc,he⟩
    exact low a ⟨c,List.mem_append.mpr (Or.inr hc),he⟩
  have h₂ (a : Answer ι) (ha : a ∈ lowMenu X k T ts) :
      3/(X.value s:ℝ)*(X.value a.tasks:ℝ) ≤ 2+b := by
    apply low
    refine ⟨a,List.mem_append.mpr (Or.inl ha),?_⟩
    apply le_trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by unfold f; positivity : (0:ℝ) ≤ 2^16*f)) (Rat.cast_nonneg.mpr hp.le))
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hp.ne')]
  obtain ⟨hr,_,hl,_⟩ := row_bounds X k s y h hy hp ids hi all hn hh h₁
  have hd := density_of_tiles X k s y ts hp hr hl hv hs (h₂ _ List.mem_cons_self)
  obtain ⟨a,ha,hg⟩ := unknown_gain X k s y T h hy hp ids hi all hn hh h₁ hd
  exact (h₂ a (List.mem_cons_of_mem _ ha)).not_gt hg

end SAP.Quantitative.Cutoff
