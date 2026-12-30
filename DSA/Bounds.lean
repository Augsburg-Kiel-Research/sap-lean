/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace DSA.Instance
variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {H : ℝ}

/-- Remove the top interval, then use its bottom as a bound for the rest. -/
theorem Fits.sum_le (hy : X.Fits y H) (t : ℚ) (s : Finset ι)
    (live : ∀ i ∈ s, X.Active i t) {u : ℝ} (hu : 0 ≤ u)
    (top : ∀ i ∈ s, y i + X.height i ≤ u) : (∑ i ∈ s, (X.height i : ℝ)) ≤ u := by
  classical
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s y h
      rw [← Finset.sum_erase_add _ _ hi]
      refine (add_le_add_left ?_ _).trans (top i hi)
      apply ih (s.erase i) (Finset.erase_ssubset hi)
        (fun j hj => live j (Finset.mem_of_mem_erase hj)) (hy.bottom i)
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      apply (hy.sep j i hne (X.meet_of_active (live j hj) (live i hi))).resolve_right
      exact not_le.mpr ((hmax j hj).trans_lt (lt_add_of_pos_right _ (X.height_pos i)))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hu

variable [Fintype ι]

theorem Fits.load_le (hy : X.Fits y H) (t : ℚ) : (X.load t : ℝ) ≤ H := by
  unfold load
  have h (s : Finset ι) : (↑(∑ i ∈ s, X.height i) : ℝ) = ∑ i ∈ s, (X.height i : ℝ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih]
  rw [h]
  exact hy.sum_le t _ (fun i hi => X.mem_live.mp hi) hy.nonneg (fun i _ => hy.top i)

theorem Fits.peak_le (hy : X.Fits y H) : (X.peak : ℝ) ≤ H := by
  have hm := Finset.max'_mem (insert (0 : ℚ) (Finset.univ.image
    (fun i => X.load (X.start i)))) (Finset.insert_nonempty _ _)
  change X.peak ∈ _ at hm
  rcases Finset.mem_insert.mp hm with hz | hi
  · simpa [hz] using hy.nonneg
  · obtain ⟨i, _, he⟩ := Finset.mem_image.mp hi
    rw [← he]
    exact hy.load_le _

variable (X)

/-- Total height of all requests in an arbitrary subset. -/
noncomputable def mass (s : Finset ι) : ℝ := ∑ i ∈ s, (X.height i : ℝ)

omit [Fintype ι] in
theorem mass_nonneg (s : Finset ι) : 0 ≤ X.mass s :=
  Finset.sum_nonneg fun i _ => (X.height_pos i).le

omit [Fintype ι] in
theorem mass_mono {s t : Finset ι} (h : s ⊆ t) : X.mass s ≤ X.mass t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => (X.height_pos i).le

/-- Order the labels arbitrarily. Every prefix defines a bottom. -/
theorem stacking : X.Feasible (X.mass Finset.univ) := by
  classical
  let e := Fintype.equivFin ι
  let s := fun i => Finset.univ.filter fun j => e j < e i
  have step (i : ι) (t : Finset ι) (hi : i ∈ t) (hst : s i ⊆ t) :
      X.mass (s i) + X.height i ≤ X.mass t := by
    have hm := X.mass_mono (Finset.insert_subset hi hst)
    simpa [mass, Finset.sum_insert, s, add_comm] using hm
  have before (i j : ι) (h : e i < e j) : X.mass (s i) + X.height i ≤ X.mass (s j) :=
    step i (s j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  refine ⟨fun i => X.mass (s i), X.mass_nonneg _, fun i => X.mass_nonneg _,
    fun i => step i _ (Finset.mem_univ i) (Finset.subset_univ _), ?_⟩
  intro i j hij _
  exact (lt_or_gt_of_ne (e.injective.ne hij)).imp (before i j) (before j i)

theorem mass_le_card_peak : X.mass Finset.univ ≤ Fintype.card ι * (X.peak : ℝ) := by
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (fun i => (X.height i : ℝ))
    (X.peak : ℝ) (fun i _ => by exact_mod_cast X.height_le_peak i)
  simpa [mass, nsmul_eq_mul] using h

theorem feasible_card_peak : X.Feasible (Fintype.card ι * (X.peak : ℝ)) := by
  obtain ⟨y, hy⟩ := X.stacking
  exact ⟨y, hy.mono X.mass_le_card_peak⟩

end DSA.Instance
