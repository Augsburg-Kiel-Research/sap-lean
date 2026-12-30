/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSpineMarks

@[expose] public section

/-!
# Computing the lifetime minima

It suffices to inspect the task start and each row arrival within its
lifetime. The DSA load bound certifies that a set of small tasks packed
with the rows respects the original slack profile at every time.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def events (i : ι) :=
  insert (X.start i) ((rows.tasks.filter fun j => X.Active i (X.start j)).image X.start)

def width (i : ι) :=
  ((events X rows i).image (slack X rows)).min'
    ((insert_nonempty _ _).image _)

theorem width_attained (i : ι) : ∃ t, X.Active i t ∧ slack X rows t = width X rows i := by
  have hh : width X rows i ∈ (events X rows i).image (slack X rows) := min'_mem _ _
  obtain ⟨t,ht,he⟩ := mem_image.mp hh
  refine ⟨t,?_,he⟩
  rcases mem_insert.mp ht with rfl | h
  · exact X.active_start i
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hj).2

theorem width_slack (i : ι) : HasSlack X rows i (width X rows i) := by
  intro t ha
  let s := (events X rows i).filter (· ≤ t)
  have hn : s.Nonempty := ⟨_,mem_filter.mpr ⟨mem_insert_self _ _,ha.1⟩⟩
  let u := s.max' hn
  obtain ⟨hm,hu⟩ := mem_filter.mp (s.max'_mem hn)
  have hl : live X rows t ⊆ live X rows u := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_,hu.trans_lt hj'.2⟩
    rcases le_total (X.start j) (X.start i) with h | h
    · exact h.trans (s.le_max' _ (mem_filter.mpr ⟨mem_insert_self _ _,ha.1⟩))
    · exact s.le_max' _ (mem_filter.mpr ⟨mem_insert_of_mem
        (mem_image_of_mem X.start (mem_filter.mpr ⟨hj,h,hj'.1.trans_lt ha.2⟩)),hj'.1⟩)
  have hw : width X rows i ≤ slack X rows u := min'_le _ _ (mem_image_of_mem _ hm)
  exact hw.trans (sub_le_sub_left (sum_le_sum_of_subset_of_nonneg hl
    (fun j _ _ => (X.pos j).le)) _)

theorem width_iff (i : ι) (b : ℚ) : b ≤ width X rows i ↔ HasSlack X rows i b := by
  obtain ⟨t,ha,he⟩ := width_attained X rows i
  exact ⟨fun h t ht => h.trans (width_slack X rows i t ht),
    fun h => (h t ha).trans_eq he⟩

theorem selected_load (t : ℚ) :
    (X.selected rows.tasks).load t = ∑ i ∈ live X rows t, X.height i := by
  rw [DSA.Instance.load,DSA.Instance.live,live,sum_filter,sum_filter]
  exact (sum_subtype rows.tasks (p := fun i => i ∈ rows.tasks) (fun _ => Iff.rfl)
    (fun i => if X.Active i t then X.height i else 0)).symm

variable {X rows}

theorem slack_nonneg (hr : X.Valid rows) (t : ℚ) : 0 ≤ slack X rows t := by
  rw [slack,← selected_load]
  exact sub_nonneg.mpr (((X.selected rows.tasks).load_le_peak t).trans hr.peak)

variable [LinearOrder ι] {s : Finset ι}

theorem Fits.slack_bound (hd : Disjoint rows.tasks s)
    (hf : X.Feasible (rows.tasks ∪ s)) (t : ℚ) :
    ∑ i ∈ s.filter (fun i => X.Active i t), X.height i ≤ slack X rows t := by
  obtain ⟨_,hy⟩ := hf
  let a : Answer ι := ⟨rows.tasks ∪ s,rows.addr⟩
  have hh : (X.selected a.tasks).load t ≤ X.capacity :=
    ((X.selected a.tasks).load_le_peak t).trans hy.peak
  rw [selected_load,live] at hh
  simp only [a,filter_union] at hh
  rw [sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))] at hh
  exact le_sub_iff_add_le'.mpr hh

theorem height_le_width (hd : Disjoint rows.tasks s)
    (hf : X.Feasible (rows.tasks ∪ s)) {i : ι} (hi : i ∈ s) :
    X.height i ≤ width X rows i := by
  apply (width_iff X rows i _).mpr
  intro t ha
  exact (single_le_sum (f := X.height) (fun j _ => (X.pos j).le)
    (mem_filter.mpr ⟨hi,ha⟩)).trans (Fits.slack_bound hd hf t)

def Opposite (X : Instance ι) (rows : Answer ι) (i : ι) : Prop :=
  ∃ j k, Left X rows i j (width X rows i) ∧ Right X rows i k (width X rows i) ∧
    decide (rows.addr j = 0) ≠ decide (rows.addr k = 0)

def reflectStack (X : Instance ι) (rows : Answer ι) (c : Bool) :=
  stack X (orient X rows rows.tasks (fun _ => c))

omit [LinearOrder ι] in
theorem reflectStack_valid (hr : Flush X rows) (c : Bool) :
    X.Valid (reflectStack X rows c) ∧ (reflectStack X rows c).tasks = rows.tasks :=
  ⟨(hr.orient (side := fun _ => c) (Subset.refl _) (by intros; rfl)).stacked,rfl⟩

theorem same_side (hr : Flush X rows) {i : ι} (h : ¬ Opposite X rows i) :
    ∃ c : Bool, ∀ j, Dangerous X rows i j (width X rows i) → decide (rows.addr j = 0) = c := by
  by_cases hn : ∃ j, Dangerous X rows i j (width X rows i)
  · obtain ⟨j,hj⟩ := hn
    refine ⟨decide (rows.addr j = 0),?_⟩
    intro k hk
    have wh := width_slack X rows i
    rcases hj.side wh with hl | hl <;> rcases hk.side wh with h' | h'
    · rw [left_unique hr wh hl h']
    · exact Eq.symm (of_not_not fun ne => h ⟨j,k,hl,h',ne⟩)
    · exact of_not_not fun ne => h ⟨k,j,h',hl,ne⟩
    · rw [right_unique hr wh hl h']
  · exact ⟨true,fun j hj => False.elim (hn ⟨j,hj⟩)⟩

theorem reflectStack_clear (hr : Flush X rows) {i : ι} (h : ¬ Opposite X rows i) :
    ∃ c : Bool, ∀ j ∈ rows.tasks, X.Meet i j →
      (reflectStack X rows c).addr j + X.height j ≤ X.capacity - width X rows i := by
  obtain ⟨c,hc⟩ := same_side hr h
  exact ⟨c,fun _ hj hm => hr.offers (Subset.refl _) (side := fun _ => c)
    (by intros; rfl) (width_slack X rows i) (fun j _ => hc j) hj hm⟩

end SAP.Quantitative.Rows
