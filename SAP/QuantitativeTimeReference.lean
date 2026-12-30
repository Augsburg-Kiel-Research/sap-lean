/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeWatch

@[expose] public section

/-!
# Realizing the reference rows by a time path

On an elementary interval all tasks meeting the interval are
simultaneously active. Thus every point of the original window is
available on every edge met by the task.
-/
namespace SAP.Quantitative.Trim.Time
open Finset Tile Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι}
    {a : Answer ι} {all : Finset ι} {i : ι} {l r : ℚ}

omit [LinearOrder ι] in
theorem Gap.active (h : Gap X l r) (hi : X.start i < r ∧ l < X.stop i) : X.Active i l :=
  ⟨le_of_not_gt (fun he => hi.1.not_ge (h.2 _ (mem_insert_of_mem
    (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))) he)),hi.2⟩

def faithful (X : Instance ι) (a : Answer ι) (e : Tile ι) :=
  ∀ i, meets X i e → ∀ z, lower X a i ≤ z → z ≤ upper X a i → openAt X z e

theorem interval_faithful (ha : Flush X a) (h : Gap X l r) :
    faithful X a (interval X a l r) := by
  intro i hi z hl hr
  have act := h.active hi
  constructor
  · apply max'_le
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact (limits X a i).1.trans hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have hh := (segment_addr ha hj).symm.trans hz
    obtain ⟨hj,hact⟩ := mem_filter.mp hj
    exact le_trans (le_max' _ _ (mem_insert_of_mem (mem_image_of_mem X.height
      (mem_filter.mpr ⟨hj,X.meet_of_active act (h.active hact),hh⟩)))) hl
  · apply le_min'
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hr.trans (limits X a i).2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have he := segment_addr ha hj
    have hh : a.addr j ≠ 0 := fun h => hz (he.trans h)
    obtain ⟨hj,hact⟩ := mem_filter.mp hj
    exact hr.trans ((min'_le _ _ (mem_insert_of_mem (mem_image_of_mem a.addr
      (mem_filter.mpr ⟨hj,X.meet_of_active act (h.active hact),hh⟩)))).trans he.ge)

omit [Fintype ι] in
theorem split_born (X : Instance ι) (s : Finset ι) {l u r : ℚ} (hl : l < u) (hr : u ≤ r) :
    X.value (born X s l r) = X.value (born X s l u) + X.value (born X s u r) := by
  have he : born X s l r = born X s l u ∪ born X s u r := by
    ext i
    simp only [born,mem_filter,mem_union]
    constructor
    · rintro ⟨hi,h₁,h₂⟩
      rcases lt_or_ge (X.start i) u with he|he
      · exact Or.inl ⟨hi,h₁,he⟩
      · exact Or.inr ⟨hi,he,h₂⟩
    · rintro (⟨hi,h₁,h₂⟩|⟨hi,h₁,h₂⟩)
      · exact ⟨hi,h₁,h₂.trans_le hr⟩
      · exact ⟨hi,hl.le.trans h₁,h₂⟩
  rw [he]
  exact sum_union (disjoint_left.mpr fun _ hi hj =>
    (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2.1)

theorem reference (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (hle : l ≤ r) :
    ∃ es, (course X).Journey (node X a l) (node X a r) es ∧
      (∀ e ∈ es, e ∈ edges X all ∧ faithful X a e) ∧
      toll X es = X.value (born X a.tasks l r) ∧ es.length ≤ (ends X).card ∧
      observes X a l r es := by
  suffices hh : ∀ n : ℕ, ∀ l ∈ ends X, l ≤ r → Tile.count (ends X) l ≤ n →
      ∃ es, (course X).Journey (node X a l) (node X a r) es ∧
        (∀ e ∈ es, e ∈ edges X all ∧ faithful X a e) ∧
        toll X es = X.value (born X a.tasks l r) ∧ es.length ≤ n ∧
        observes X a l r es from
    hh _ _ hl hle (card_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro l hl _ hc
    exact False.elim ((card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,le_rfl⟩⟩).not_ge hc)
  | succ n ih =>
    intro l hl hle hc
    rcases hle.eq_or_lt with rfl|h
    · have he : born X a.tasks l l = ∅ := eq_empty_iff_forall_notMem.mpr
        fun _ hi => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hi).2.1
      exact ⟨[],.stay _,by simp,by simp [he,toll,Instance.value],by simp,
        fun _ hl hr => (hr.not_ge hl).elim⟩
    let s := (ends X).filter (l < ·)
    have hr' : r ∈ s := mem_filter.mpr ⟨hr,h⟩
    let u := s.min' ⟨_,hr'⟩
    have hu := mem_filter.mp (s.min'_mem ⟨_,hr'⟩)
    have hg : Gap X l u := ⟨hu.2,fun z hz h => min'_le _ _ (mem_filter.mpr ⟨hz,h⟩)⟩
    have hd' : Tile.count (ends X) u < Tile.count (ends X) l := by
      apply card_lt_card
      exact ⟨fun _ hz =>
        mem_filter.mpr ⟨(mem_filter.mp hz).1,hg.1.le.trans (mem_filter.mp hz).2⟩,
        fun hs => hg.1.not_ge (mem_filter.mp (hs (mem_filter.mpr ⟨hl,le_rfl⟩))).2⟩
    have ur : u ≤ r := min'_le _ _ hr'
    obtain ⟨es,he,hm,hp,hn,ho⟩ := ih u hu.1 ur (by omega)
    have h₁ := align ha hg.1 l (Or.inl rfl)
    have h₂ := align ha hg.1 u (Or.inr rfl)
    refine ⟨interval X a l u :: es,.next h₁ (by rw [← h₂] at he; exact he),?_,?_,Nat.succ_le_succ hn,
      (observes.interval ha l u).append ho⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨interval_mem ha hd hl hu.1 hg,interval_faithful ha hg⟩
      · exact hm _ he
    · rw [split_born _ _ hg.1 ur,← hp,← interval_pay]
      simp only [toll,List.map_cons,List.sum_cons]

end SAP.Quantitative.Trim.Time
