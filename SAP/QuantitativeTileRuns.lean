/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileBound

@[expose] public section

/-!
# Cutting time into runs of unchanged occupancy

Each cut after the initial one is a row event or the last input
endpoint. A task facing the same pair throughout its lifetime cannot
straddle such an event. At most two explicit tasks meet a run.
-/
namespace SAP.Quantitative.Tile
open Finset Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι)

def terminal := (ends X).max' (insert_nonempty _ _)

def events (a : Answer ι) :=
  insert (terminal X) ((a.tasks.image X.start) ∪ (a.tasks.image X.stop))

omit [LinearOrder ι] in
theorem events_sub (a : Answer ι) : events X a ⊆ ends X := by
  intro t ht
  rcases mem_insert.mp ht with rfl | he
  · exact max'_mem _ _
  · exact mem_insert_of_mem ((union_subset_union
      (image_mono _ (subset_univ _)) (image_mono _ (subset_univ _))) he)

omit [LinearOrder ι] in
theorem final_time (i : ι) : X.stop i ≤ terminal X :=
  le_max' _ _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))

variable {X} {a : Answer ι} {s : Finset ι} {l r : ℚ} {i : ι}

omit [LinearOrder ι] in
theorem next_event {d : ℚ} (hp : 0 < balance X a s d l) :
    ∃ r ∈ events X a, l < r ∧ ∀ t ∈ events X a, l < t → r ≤ t := by
  have he : l < terminal X := by
    by_contra! hz
    have hh (u : Finset ι) : tail X u l = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun i hi =>
        (X.valid i).not_ge ((final_time X i).trans (hz.trans (mem_filter.mp hi).2))
    simp [balance,hh,Instance.value] at hp
  let v := (events X a).filter (l < ·)
  have hn : v.Nonempty := ⟨_,mem_filter.mpr ⟨mem_insert_self _ _,he⟩⟩
  have hh := mem_filter.mp (v.min'_mem hn)
  exact ⟨_,hh.1,hh.2,fun _ ht hm => min'_le _ _ (mem_filter.mpr ⟨ht,hm⟩)⟩

omit [LinearOrder ι] in
theorem run_size (ha : Flush X a)
    (h : ∀ t ∈ events X a, l < t → r ≤ t) : (crossing X a.tasks l r).card ≤ 2 := by
  apply ha.two (filter_subset _ _) (time := l)
  intro j hj
  obtain ⟨hj,hl,hr⟩ := mem_filter.mp hj
  exact ⟨le_of_not_gt (fun he => hl.not_ge (h _ (mem_insert_of_mem
    (mem_union_left _ (mem_image_of_mem _ hj))) he)),hr⟩

theorem avoids_event (hi : ConstantPair X a i) (hr : r ∈ events X a)
    (hl : X.start i < r) : X.stop i ≤ r := by
  rcases mem_insert.mp hr with rfl | he
  · exact final_time _ _
  by_contra! hh
  have ha := Runs.fixed_of_pair hi
  rcases mem_union.mp he with hj | hj
  · obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    exact hl.not_ge (ha j hj' ⟨hl.trans (X.valid j),hh⟩).1
  · obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    exact hh.not_ge (ha j hj' ⟨hl,(X.valid j).trans hh⟩).2

omit [Fintype ι] in
theorem constant_inside (hi : ConstantPair X a i) (hl : l ≤ X.start i)
    (hr : X.stop i ≤ r) : ConstantPair X (segment X a l r) i := by
  obtain ⟨j,k,ne,h⟩ := hi
  refine ⟨j,k,ne,?_⟩
  intro t ht
  rw [← h t ht]
  ext z
  simp only [live,segment,rows,crossing,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1.trans_lt (ht.2.trans_le hr),
    (hl.trans ht.1).trans_lt h.2.2⟩,h.2⟩⟩

end SAP.Quantitative.Tile
