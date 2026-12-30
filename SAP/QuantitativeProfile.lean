/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeReflections

@[expose] public section

/-!
# Witness times and the weak profile load estimate

For the unthinned small-task comparison, the simultaneous height of
tasks with lifetime minimum at most z is at most 2z. The latest left
witness and earliest right witness suffice.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def Load (s : Finset ι) : Prop :=
  ∀ t, ∑ i ∈ s.filter (fun i => X.Active i t), X.height i ≤ slack X rows t

theorem lifetime_witness (i : ι) :
    ∃ t ∈ events X rows i, X.Active i t ∧ slack X rows t = width X rows i := by
  have hh : width X rows i ∈ (events X rows i).image (slack X rows) := min'_mem _ _
  obtain ⟨t,ht,he⟩ := mem_image.mp hh
  refine ⟨t,ht,?_,he⟩
  rcases mem_insert.mp ht with rfl | h
  · exact X.active_start i
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hj).2

def witnesses (i : ι) :=
  (events X rows i).filter (fun t => X.Active i t ∧ slack X rows t = width X rows i)

theorem witnesses_ne (i : ι) : (witnesses X rows i).Nonempty := by
  obtain ⟨t,ht,he⟩ := lifetime_witness X rows i
  exact ⟨t,mem_filter.mpr ⟨ht,he⟩⟩

def witness (i : ι) := (witnesses X rows i).min' (witnesses_ne X rows i)

theorem witness_active (i : ι) : X.Active i (witness X rows i) :=
  (mem_filter.mp ((witnesses X rows i).min'_mem _)).2.1

theorem witness_eq (i : ι) : slack X rows (witness X rows i) = width X rows i :=
  (mem_filter.mp ((witnesses X rows i).min'_mem _)).2.2

variable {X rows} {s u : Finset ι} {i : ι} {t : ℚ}

theorem Load.restrict (h : Load X rows s) (hu : u ⊆ s) : Load X rows u :=
  fun t => (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hu)
    (fun j _ _ => (X.pos j).le)).trans (h t)

theorem Load.at_witness (h : Load X rows s) (hu : u ⊆ s)
    (ha : ∀ j ∈ u, X.Active j (witness X rows i)) : ∑ j ∈ u, X.height j ≤ width X rows i := by
  have he := h.restrict hu (witness X rows i)
  rwa [filter_true_of_mem ha,witness_eq] at he

theorem Load.height (h : Load X rows s) (hi : i ∈ s) : X.height i ≤ width X rows i :=
  (single_le_sum (f := X.height) (fun j _ => (X.pos j).le)
    (mem_filter.mpr ⟨hi,witness_active X rows i⟩)).trans
    ((h _).trans_eq (witness_eq X rows i))

theorem Load.pos (h : Load X rows s) (hi : i ∈ s) : 0 < width X rows i :=
  (X.pos i).trans_le (h.height hi)

theorem nearest_left (hn : u.Nonempty)
    (ha : ∀ i ∈ u, X.Active i t) (hw : ∀ i ∈ u, witness X rows i ≤ t) :
    ∃ i ∈ u, ∀ j ∈ u, X.Active j (witness X rows i) := by
  obtain ⟨i,hi,he⟩ := exists_max_image u (witness X rows) hn
  exact ⟨i,hi,fun j hj => ⟨(witness_active X rows j).1.trans (he j hj),
    (hw i hi).trans_lt (ha j hj).2⟩⟩

theorem nearest_right (hn : u.Nonempty)
    (ha : ∀ i ∈ u, X.Active i t) (hw : ∀ i ∈ u, t ≤ witness X rows i) :
    ∃ i ∈ u, ∀ j ∈ u, X.Active j (witness X rows i) := by
  obtain ⟨i,hi,he⟩ := exists_min_image u (witness X rows) hn
  exact ⟨i,hi,fun j hj => ⟨(ha j hj).1.trans (hw i hi),
    (he j hj).trans_lt (witness_active X rows j).2⟩⟩

theorem Load.nearest_bound (h : Load X rows s) (hu : u ⊆ s)
    {z : ℚ} (hz : 0 ≤ z) (hw : ∀ i ∈ u, width X rows i ≤ z)
    (hp : u.Nonempty → ∃ i ∈ u, ∀ j ∈ u, X.Active j (witness X rows i)) :
    ∑ i ∈ u, X.height i ≤ z := by
  by_cases hn : u.Nonempty
  · obtain ⟨i,hi,ha⟩ := hp hn
    exact (h.at_witness hu ha).trans (hw i hi)
  · simpa [not_nonempty_iff_eq_empty.mp hn] using hz

theorem Load.bound (h : Load X rows s) (hu : u ⊆ s)
    {z : ℚ} (hz : 0 ≤ z) (ha : ∀ i ∈ u, X.Active i t) (hw : ∀ i ∈ u, width X rows i ≤ z) :
    ∑ i ∈ u, X.height i ≤ 2*z := by
  rw [← sum_filter_add_sum_filter_not u (fun i => witness X rows i ≤ t),two_mul]
  apply add_le_add
  · apply h.nearest_bound ((filter_subset _ _).trans hu) hz (fun i hi => hw i (mem_filter.mp hi).1)
    exact fun hn => nearest_left hn (fun i hi => ha i (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2)
  · apply h.nearest_bound ((filter_subset _ _).trans hu) hz (fun i hi => hw i (mem_filter.mp hi).1)
    exact fun hn => nearest_right hn (fun i hi => ha i (mem_filter.mp hi).1)
      (fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le)

theorem Load.class_load (h : Load X rows s) (n : ℤ) (t : ℚ) :
    ∑ i ∈ s.filter (fun i => Bands.bucket X rows i = n ∧ X.Active i t), X.height i ≤
      8 * Bands.size n := by
  rw [Bands.size,show 8*(Tiny.pow2 n / 2) = 2*(2*Tiny.pow2 n) by ring]
  apply h.bound (filter_subset _ _) (mul_nonneg (by norm_num) (Tiny.positive n).le)
    (fun _ hi => (mem_filter.mp hi).2.2)
  intro i hi
  obtain ⟨hi',he,_⟩ := mem_filter.mp hi
  rw [← he]
  exact (Tiny.bracket (h.pos hi')).2.le

end SAP.Quantitative.Rows
