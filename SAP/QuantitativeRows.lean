/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBlocks

@[expose] public section

/-!
# A block trial with two fixed rows

Given rational rows flush to the edges, recover the whole admissible
window of each candidate from the rows. The comparison may use an
arbitrary subfamily and real addresses. The algorithm keeps every row
task and compares the additional profit against the moment bound.
-/
namespace SAP.Quantitative.Rows

open Finset Windows Shifts

variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def lower (i : ι) : ℚ :=
  (insert 0 ((rows.tasks.filter (fun j => X.Meet i j ∧ rows.addr j = 0)).image X.height)).max'
    (insert_nonempty _ _)

def upper (i : ι) : ℚ :=
  (insert X.capacity ((rows.tasks.filter (fun j => X.Meet i j ∧ rows.addr j ≠ 0)).image rows.addr)).min'
    (insert_nonempty _ _)

structure Flush : Prop where
  valid : X.Valid rows
  edges : ∀ i ∈ rows.tasks, rows.addr i = 0 ∨ rows.addr i + X.height i = X.capacity

theorem limits (i : ι) : 0 ≤ lower X rows i ∧ upper X rows i ≤ X.capacity :=
  ⟨le_max' _ _ (mem_insert_self _ _),min'_le _ _ (mem_insert_self _ _)⟩

theorem separate {i j : ι} (hj : j ∈ rows.tasks) (hm : X.Meet i j) :
    rows.addr j + X.height j ≤ lower X rows i ∨ upper X rows i ≤ rows.addr j := by
  by_cases h : rows.addr j = 0
  · left
    rw [h,zero_add]
    exact le_max' _ _ (mem_insert_of_mem
      (mem_image_of_mem X.height (mem_filter.mpr ⟨hj,hm,h⟩)))
  · exact Or.inr (min'_le _ _ (mem_insert_of_mem
      (mem_image_of_mem rows.addr (mem_filter.mpr ⟨hj,hm,h⟩))))

variable {X rows} {s : Finset ι} {y : ι → ℝ}

theorem Flush.window (hr : Flush X rows) (hy : X.Fits s y) (i : ι) (hi : i ∈ s)
    (sep : ∀ j ∈ rows.tasks, X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j) :
    (lower X rows i : ℝ) ≤ y i ∧ y i + X.height i ≤ upper X rows i := by
  have hl (a : ℚ) (ha : a ∈ insert 0 ((rows.tasks.filter (fun j =>
      X.Meet i j ∧ rows.addr j = 0)).image X.height)) : (a : ℝ) ≤ y i := by
    rcases mem_insert.mp ha with rfl | ha
    · simpa using hy.bottom i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨hj,hm,hz⟩ := mem_filter.mp hj
    have := sep j hj hm
    rw [hz,Rat.cast_zero] at this
    rcases this with h | h <;> linarith [hy.bottom i hi,X.height_pos i]
  have hu (a : ℚ) (ha : a ∈ insert X.capacity ((rows.tasks.filter (fun j =>
      X.Meet i j ∧ rows.addr j ≠ 0)).image rows.addr)) : y i + X.height i ≤ a := by
    rcases mem_insert.mp ha with rfl | ha
    · exact hy.top i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨hj,hm,hz⟩ := mem_filter.mp hj
    have ht : (rows.addr j:ℝ) + X.height j = X.capacity := by
      exact_mod_cast (hr.edges j hj).resolve_left hz
    rcases sep j hj hm with h | h
    · linarith [hy.top i hi,X.height_pos i]
    · exact h
  exact ⟨hl _ (max'_mem _ _),hu _ (min'_mem _ _)⟩

variable [LinearOrder ι]
def join (rows a : Answer ι) : Answer ι :=
  ⟨rows.tasks ∪ a.tasks,fun i => if i ∈ rows.tasks then rows.addr i else a.addr i⟩

theorem merge {a : Answer ι} (hr : X.Valid rows)
    (ha : InWindows X (lower X rows) (upper X rows) a.tasks (fun i => a.addr i))
    (hd : Disjoint rows.tasks a.tasks) :
    X.Valid (join rows a) ∧ X.value (join rows a).tasks = X.value rows.tasks + X.value a.tasks := by
  have skip (i : ι) (hi : i ∈ a.tasks) : i ∉ rows.tasks := fun h => disjoint_left.mp hd h hi
  have cross (i : ι) (hi : i ∈ a.tasks) (j : ι) (hj : j ∈ rows.tasks) (hm : X.Meet i j) :
      (rows.addr j:ℝ) + X.height j ≤ a.addr i ∨ (a.addr i:ℝ) + X.height i ≤ rows.addr j := by
    rcases separate X rows hj hm with h | h
    · left
      rw [← Rat.cast_add]
      exact (Rat.cast_le.mpr h).trans (ha.range i hi).1
    · exact Or.inr ((ha.range i hi).2.trans (Rat.cast_le.mpr h))
  refine ⟨?_,sum_union hd⟩
  unfold Instance.Valid join
  dsimp only
  constructor
  · intro i hi
    rcases mem_union.mp hi with h | h
    · rw [ite_eq_left h]; exact hr.bottom i h
    · rw [ite_eq_right (skip i h)]; exact ha.fits.bottom i h
  · intro i hi
    rcases mem_union.mp hi with h | h
    · rw [ite_eq_left h]; exact hr.top i h
    · rw [ite_eq_right (skip i h)]; exact ha.fits.top i h
  · intro i hi j hj ne hm
    rcases mem_union.mp hi with hu | hu <;> rcases mem_union.mp hj with hv | hv
    · rw [ite_eq_left hu,ite_eq_left hv]; exact hr.sep i hu j hv ne hm
    · rw [ite_eq_left hu,ite_eq_right (skip j hv)]
      exact cross j hv i hu (X.meet_symm hm)
    · rw [ite_eq_right (skip i hu),ite_eq_left hv]
      exact (cross i hu j hv hm).symm
    · rw [ite_eq_right (skip i hu),ite_eq_right (skip j hv)]
      exact ha.fits.sep i hu j hv ne hm

variable {all : Finset ι} {start marks : ι → ℕ} {points : ℕ → ℚ}

def trial (n : ℕ) (X : Instance ι) (rows : Answer ι) (all : Finset ι) (start marks : ι → ℕ) :=
  join rows (byScales n X (lower X rows) (upper X rows) all start marks)

theorem trial_valid (hr : X.Valid rows) (hd : Disjoint rows.tasks all)
    (h : Marked X all start marks points) (n : ℕ) :
    X.Valid (trial n X rows all start marks) ∧
    X.value (trial n X rows all start marks).tasks = X.value rows.tasks +
      X.value (byScales n X (lower X rows) (upper X rows) all start marks).tasks := by
  obtain ⟨hs,hv⟩ := byScales_valid n (fun i _ => limits X rows i) h
  exact merge hr hv (hd.mono_right hs)

omit [LinearOrder ι] in
theorem comparison_windows (hr : Flush X rows) (hd : Disjoint rows.tasks all)
    (hs : s ⊆ all) (hy : X.Fits s y)
    (sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j) :
    InWindows X (lower X rows) (upper X rows) s y := by
  refine ⟨hy,fun i hi => hr.window hy i hi ?_⟩
  intro j hj hm
  exact sep i hi j hj (fun he => disjoint_left.mp hd hj (he ▸ hs hi)) hm

/-- All the parameters in `trial` are data. The comparison and touches
are used only to bound the returned value. -/
theorem trial_bound {n : ℕ} (hn : 7 ≤ n) (hr : Flush X rows)
    (hd : Disjoint rows.tasks all) (h : Marked X all start marks points)
    (hs : s ⊆ all) (hy : X.Fits s y)
    (sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j)
    (touches : ι → ℕ) (hm : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2*touches i) :
    (X.value rows.tasks:ℝ) +
      ((X.value s:ℝ) - 2*moment s (fun i => (X.profit i : ℝ)) touches/128)/28 ≤
        (X.value (trial n X rows all start marks).tasks:ℝ) := by
  rw [(trial_valid hr.valid hd h n).2,Rat.cast_add]
  exact add_le_add_right (byScales_bound hn (fun i _ => limits X rows i) h
    (comparison_windows hr hd hs hy sep) hs touches hm) _

/-- If the normalized survivor mass is at least 0.98 and the normalized
first moment is at most nine, this gives the strict 0.029 gain. -/
theorem trial_gain {n : ℕ} (hn : 7 ≤ n) (hr : Flush X rows)
    (hd : Disjoint rows.tasks all) (h : Marked X all start marks points)
    (hs : s ⊆ all) (hy : X.Fits s y)
    (sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j)
    (touches : ι → ℕ) (hm : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2*touches i)
    {scale : ℝ} (hsc : 0 ≤ scale)
    (hp : 98/100 ≤ scale*(X.value s:ℝ))
    (hk : scale*moment s (fun i => (X.profit i : ℝ)) touches ≤ 9) :
    scale*(X.value rows.tasks:ℝ) + 29/1000 <
      scale*(X.value (trial n X rows all start marks).tasks:ℝ) := by
  have hh := trial_bound hn hr hd h hs hy sep touches hm
  have hl := mul_le_mul_of_nonneg_left hh hsc
  linarith only [hl,hp,hk]

end SAP.Quantitative.Rows
