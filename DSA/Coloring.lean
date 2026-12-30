/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DSA.Instance
variable {ι : Type} (X : Instance ι)

/-- Interval coloring, including ties and coincident intervals. Remove a last
arrival. All of its remaining neighbors are simultaneously live at its start. -/
theorem coloring (s : Finset ι) (k : ℕ)
    (bound : ∀ t, (s.filter fun i => X.Active i t).card ≤ k) :
    ∃ c : ι → ℕ, (∀ i ∈ s, c i < k) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j → c i ≠ c j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i, hi, last⟩ := Finset.exists_max_image s X.start h
      obtain ⟨c, hc, hne⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
        (fun t => (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.erase_subset _ _))).trans (bound t))
      let now := fun j => X.Active j (X.start i)
      let busy := (s.erase i).filter now
      have hlt : busy ⊂ s.filter now := by
        apply (Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter now (Finset.erase_subset _ _))).mpr
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, X.active_start i⟩,
          fun h => Finset.notMem_erase i s (Finset.mem_filter.mp h).1⟩
      have hl : (busy.image c).card < (Finset.range k).card := by
        rw [Finset.card_range]
        exact Finset.card_image_le.trans_lt
          ((Finset.card_lt_card hlt).trans_le (bound (X.start i)))
      obtain ⟨r, hr, free⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
      have avail (j : ι) (hj : j ∈ s) (hji : j ≠ i) (hm : X.Meet i j) : c j ≠ r := by
        have hb : j ∈ busy := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hji, hj⟩, last j hj, hm.1⟩
        exact fun e => free (Finset.mem_image.mpr ⟨j, hb, e⟩)
      refine ⟨fun j => if j = i then r else c j, ?_, ?_⟩
      · intro j hj
        dsimp only
        split
        · exact Finset.mem_range.mp hr
        · exact hc j (Finset.mem_erase.mpr ⟨by assumption, hj⟩)
      · intro a ha b hb hab hm
        by_cases hai : a = i
        · subst a
          simpa [hab.symm] using (avail b hb hab.symm hm).symm
        by_cases hbi : b = i
        · subst b
          simpa [hai] using avail a ha hai (X.meet_symm hm)
        simpa [hai, hbi] using hne a (Finset.mem_erase.mpr ⟨hai, ha⟩)
          b (Finset.mem_erase.mpr ⟨hbi, hb⟩) hab hm
    · exact ⟨fun _ => 0, by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩

variable [Fintype ι]

theorem card_live_le {k : ℕ} (unit : ∀ i, 1 ≤ X.height i) (hk : X.peak ≤ k)
    (t : ℚ) : (X.live t).card ≤ k := by
  have h : (∑ _i ∈ X.live t, (1 : ℚ)) ≤ X.load t :=
    Finset.sum_le_sum fun i _ => unit i
  have h' := (h.trans (X.load_le_peak t)).trans hk
  simpa using h'

/-- The ceiling for exact integer search depends only on the integer peak.
Using a full peak of vertical space per color is enough. -/
theorem feasible_square {k : ℕ} (unit : ∀ i, 1 ≤ X.height i) (hk : X.peak ≤ k) :
    X.Feasible ((k : ℝ) ^ 2) := by
  obtain ⟨c, hc, hne⟩ := X.coloring Finset.univ k (X.card_live_le unit hk)
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have row (i : ι) : (c i : ℝ) * k + X.height i ≤ ((c i : ℝ) + 1) * k := by
    rw [add_mul, one_mul]
    exact add_le_add_right (by exact_mod_cast (X.height_le_peak i).trans hk) _
  have before (i j : ι) (lt : c i < c j) :
      (c i : ℝ) * k + X.height i ≤ (c j : ℝ) * k :=
    (row i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt lt) hk0)
  refine ⟨fun i => (c i : ℝ) * k, sq_nonneg _, fun i => mul_nonneg (Nat.cast_nonneg _) hk0,
    ?_, ?_⟩
  · intro i
    rw [sq]
    exact (row i).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt (hc i (Finset.mem_univ _))) hk0)
  · intro i j hij hm
    exact (lt_or_gt_of_ne (hne i (Finset.mem_univ _) j (Finset.mem_univ _) hij hm)).imp
      (before i j) (before j i)

end DSA.Instance
