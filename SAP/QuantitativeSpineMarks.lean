/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOrient
public import SAP.QuantitativeBlockScore

@[expose] public section

/-!
# Marks obtained from actual spine tasks

Use the start and the last input start in each spine interval. Both samples
are inside the interval. This avoids endpoint ambiguity at simultaneous
arrivals and departures. A task crossing no sample is enclosed in every
spine lifetime it meets. In particular with two dangerous neighbors, it
lies in a run of their constant pair.
-/
namespace SAP.Quantitative.Rows
open Finset Shifts

variable {ι : Type} (X : Instance ι) (all : Finset ι)

def late (j : ι) := (insert (X.start j)
  ((all.filter fun i => X.Active j (X.start i)).image X.start)).max' (insert_nonempty _ _)

theorem late_active (j : ι) : X.Active j (late X all j) := by
  have hh : late X all j ∈ insert (X.start j)
      ((all.filter fun i => X.Active j (X.start i)).image X.start) := max'_mem _ _
  rcases mem_insert.mp hh with he | h
  · rw [he]; exact X.active_start j
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  rw [← he]
  exact (mem_filter.mp hi).2

variable [LinearOrder ι] (rows : Answer ι)

def touched (i : ι) := (spine X rows).filter (X.Meet i)

def samples := (spine X rows).image X.start ∪ (spine X rows).image (late X all)

def times := (samples X all rows).sort (· ≤ ·)

def markCount :=
  countMarks X (times X all rows).length (points X all (times X all rows))

theorem times_sorted : (times X all rows).SortedLE :=
  (sortedLT_sort _).sortedLE

theorem mark_iff (i : ι) :
    1 ≤ markCount X all rows i ↔ ∃ t ∈ samples X all rows, X.Active i t := by
  change 0 < (indices X (times X all rows).length (points X all (times X all rows)) i).card ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hk,ha⟩ := mem_filter.mp hk
    have hl := mem_range.mp hk
    rw [points,dite_eq_left hl] at ha
    exact ⟨_,(mem_sort (· ≤ ·)).mp (List.getElem_mem hl),ha⟩
  · rintro ⟨t,ht,ha⟩
    have hh : t ∈ times X all rows := (mem_sort (· ≤ ·)).mpr ht
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hh
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,by rw [points,dite_eq_left hk]; exact ha⟩⟩

theorem mark_bound (i : ι) : markCount X all rows i ≤ 2*(touched X rows i).card := by
  let ts := times X all rows
  let p := points X all ts
  let s := touched X rows i
  have hn : ts.Nodup := sort_nodup _ _
  have bound : (s.image X.start ∪ s.image (late X all)).card ≤ 2*s.card :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (le_of_eq (two_mul _).symm))
  apply le_trans _ bound
  change (indices X ts.length p i).card ≤ _
  apply card_le_card_of_injOn p
  · intro k hk
    obtain ⟨hk,ha⟩ := mem_filter.mp hk
    have hl : k < ts.length := mem_range.mp hk
    have hp : p k = ts[k] := dite_eq_left hl
    have ht : p k ∈ samples X all rows := hp.symm ▸ (mem_sort (· ≤ ·)).mp (List.getElem_mem hl)
    rcases mem_union.mp ht with h | h
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      have aj : X.Active j (p k) := he ▸ X.active_start j
      exact mem_union_left _ (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨hj,X.meet_of_active ha aj⟩,he⟩)
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      have aj : X.Active j (p k) := he ▸ late_active X all j
      exact mem_union_right _ (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨hj,X.meet_of_active ha aj⟩,he⟩)
  · intro k hk l hl he
    have h1 : k < ts.length := mem_range.mp (mem_filter.mp hk).1
    have h2 : l < ts.length := mem_range.mp (mem_filter.mp hl).1
    have e1 : p k = ts[k] := dite_eq_left h1
    have e2 : p l = ts[l] := dite_eq_left h2
    exact hn.getElem_inj_iff.mp (e1.symm.trans (he.trans e2))

variable {X all rows} {i j k : ι} {b : ℚ}

theorem no_mark_enclosed (hi : i ∈ all) (h : markCount X all rows i = 0)
    (hj : j ∈ touched X rows i) : Encloses X j i := by
  obtain ⟨hj,hm⟩ := mem_filter.mp hj
  have skip (t : ℚ) (ht : t ∈ samples X all rows) : ¬ X.Active i t := by
    intro ha
    have := (mark_iff X all rows i).mpr ⟨t,ht,ha⟩
    omega
  have ha := skip _ (mem_union_left _ (mem_image_of_mem X.start hj))
  have hs : X.start j ≤ X.start i :=
    le_of_not_gt (fun he => ha ⟨he.le,hm.2⟩)
  have he := skip _ (mem_union_right _ (mem_image_of_mem (late X all) hj))
  have hl : X.start i ≤ late X all j :=
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem X.start
      (mem_filter.mpr ⟨hi,hs,hm.1⟩)))
  exact ⟨hs,(le_of_not_gt fun h' => he ⟨hl,h'⟩).trans (late_active X all j).2.le⟩

theorem no_mark_pair (hr : Flush X rows) (hi : i ∈ all) (h : markCount X all rows i = 0)
    (hb : HasSlack X rows i b) (hj : Dangerous X rows i j b)
    (hk : Dangerous X rows i k b) (ne : j ≠ k) :
    ∀ t, X.Active i t → live X rows t = {j,k} := by
  have hj' := no_mark_enclosed hi h (mem_filter.mpr ⟨hj.spine_mem hr hb,hj.2.1⟩)
  have hk' := no_mark_enclosed hi h (mem_filter.mpr ⟨hk.spine_mem hr hb,hk.2.1⟩)
  exact fun _ ha => hr.pair_live hj.1 hk.1 ne (hj'.active ha) (hk'.active ha)

def withoutLeaves (X : Instance ι) (rows : Answer ι) : Answer ι :=
  ⟨spine X rows,rows.addr⟩

theorem Flush.withoutLeaves_flush (hr : Flush X rows) : Flush X (withoutLeaves X rows) :=
  ⟨hr.valid.restrict (fun _ hm => spine_mem hm),fun j hj => hr.edges j (spine_mem hj)⟩

theorem row_split (X : Instance ι) (rows : Answer ι) :
    X.value (withoutLeaves X rows).tasks + X.value (leaves X rows) = X.value rows.tasks := by
  rw [add_comm]
  exact sum_sdiff (show spine X rows ⊆ rows.tasks from fun _ hm => spine_mem hm)

def spineTrial (X : Instance ι) (rows : Answer ι) (all : Finset ι) :=
  solve X (withoutLeaves X rows) all (times X all rows)

theorem spineTrial_valid (hr : Flush X rows) (hd : Disjoint rows.tasks all) :
    X.Valid (spineTrial X rows all) :=
  solve_valid hr.withoutLeaves_flush.valid (hd.mono_left fun _ hm => spine_mem hm)
    (times_sorted X all rows)

theorem spineTrial_gain {s : Finset ι} {y : ι → ℝ}
    (hr : Flush X rows) (hd : Disjoint rows.tasks all) (hs : s ⊆ all) (hy : X.Fits s y)
    (sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j)
    (hm : ∀ i ∈ s, ∃ t ∈ samples X all rows, X.Active i t)
    {scale : ℝ} (hsc : 0 ≤ scale)
    (hp : 98/100 ≤ scale*(X.value s:ℝ))
    (hk : scale*moment s (fun i => (X.profit i : ℝ)) (fun i => (touched X rows i).card) ≤ 9) :
    scale*((X.value rows.tasks:ℝ) - X.value (leaves X rows)) + 29/1000 <
      scale*(X.value (spineTrial X rows all).tasks:ℝ) := by
  rw [← row_split X rows,Rat.cast_add,add_sub_cancel_right]
  exact solve_gain hr.withoutLeaves_flush (hd.mono_left fun _ hj => spine_mem hj)
    (times_sorted X all rows) hs hy
    (fun i hi j hj => sep i hi j (spine_mem hj)) _
    (fun i hi => ⟨(mark_iff X all rows i).mpr (hm i hi),mark_bound X all rows i⟩) hsc hp hk

end SAP.Quantitative.Rows
