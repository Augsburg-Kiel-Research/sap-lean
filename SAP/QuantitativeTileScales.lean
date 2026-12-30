/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileQuarter

@[expose] public section

/-!
# A single search for every scale and shift

The lower bound counts only the rows that actually remain. In
particular, applying it to the spine automatically deducts exactly
the leaf profit, independently of the placement of the leaves.
-/
namespace SAP.Quantitative.Tile
open Finset Rows Shifts
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι}
    {a : Answer ι} {s all : Finset ι} {k : ℕ} {y : ι → ℝ}
    {start marks : ι → ℕ} {points : ℕ → ℚ}

attribute [local irreducible] cut

theorem cut_assigned (ha : Flush X a) (hd : Disjoint a.tasks all) (hs : s ⊆ all)
    (hy : X.Fits s y) (sep : ∀ i ∈ s, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
      (a.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ a.addr j)
    (hk : 0 < k) (h : Marked X all start marks points)
    (size : ∀ i ∈ s, (neighbors X a i).card ≤ k) (j : ℕ) :
    (X.value a.tasks:ℝ) + assigned s (fun i => (X.profit i:ℝ)) marks j / 4 ≤
      X.value (cut X all k).tasks := by
  obtain ⟨u,_,hw⟩ := exists_shift s start marks (fun i => (X.profit i:ℝ))
    (show 0 < 2^j by positivity)
  have he : (2:ℝ) * ((2^j : ℕ) : ℝ) = 2^(j+1) := by simp [pow_succ']
  simp only [he] at hw
  rw [← Windows.cast_profit] at hw
  have ht := h.restrict hs
  have hs' : chosen s start marks (2^j) u ⊆ s := filter_subset _ _
  have g : Groups X a (chosen s start marks (2^j) u) (Shifts.block start (2^j) u)
      (fun z => points (middle (2^j) u z)) k :=
    ⟨fun _ hi => ht.active_middle hi,fun _ hi _ hj => ht.different hi hj,
      fun i hi => size _ (hs' hi)⟩
  have hb := cut_bound all ha hd (hs'.trans hs) (hy.restrict hs')
    (fun i hi => sep i (hs' hi)) hk g
  have hv := Rat.cast_le (K := ℝ) |>.mpr hb
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hv
  exact le_trans (add_le_add_right (div_le_div_of_nonneg_right hw (by norm_num)) _) hv

theorem cut_bounded (ha : Flush X a) (hd : Disjoint a.tasks all) (hs : s ⊆ all)
    (hy : X.Fits s y) (sep : ∀ i ∈ s, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
      (a.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ a.addr j)
    (hk : 0 < k) (h : Marked X all start marks points)
    (size : ∀ i ∈ s, (neighbors X a i).card ≤ k)
    (hw : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2^28) :
    (X.value a.tasks:ℝ) + (X.value s:ℝ) / 232 ≤ X.value (cut X all k).tasks := by
  have hh : (X.value s:ℝ)/2 ≤ ∑ _j ∈ range 29,
      4*((X.value (cut X all k).tasks:ℝ) - X.value a.tasks) := by
    refine (Windows.bounded_hit hw X).trans (sum_le_sum ?_)
    intro j _
    linarith only [cut_assigned ha hd hs hy sep hk h size j]
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  norm_num at hh
  linarith only [hh]

theorem cut_spine (ha : Flush X a) (hd : Disjoint a.tasks all) (hs : s ⊆ all)
    (hy : X.Fits s y) (sep : ∀ i ∈ s, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
      (a.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ a.addr j)
    (hk : 0 < k) (size : ∀ i ∈ s, (touched X a i).card ≤ k) (j : ℕ) :
    ((X.value a.tasks:ℝ) - X.value (leaves X a)) +
      assigned s (fun i => (X.profit i:ℝ)) (markCount X all a) j / 4 ≤
        X.value (cut X all k).tasks := by
  rw [← row_split X a,Rat.cast_add,add_sub_cancel_right]
  exact cut_assigned ha.withoutLeaves_flush (hd.mono_left fun _ hi => spine_mem hi)
    hs hy (fun i hi j hj => sep i hi j (spine_mem hj)) hk
    (list_marks X all (times_sorted X all a)) size j

end SAP.Quantitative.Tile
