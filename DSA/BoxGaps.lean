/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxPalette

@[expose] public section

/-!
# Changes inherited by a gap

A gap is named by the marks at or before a point. Every marked job meeting a
gap covers either the first or the last of a finite set of witness slots in
that gap. Thus at most twice the peak number of marked jobs meet it.
An older job cannot change there if its endpoints were marked.
-/

namespace DSA.Box

open Finset

variable {ι : Type} {X : Instance ι} {A B : Finset ι} {R : ℕ} {D : ℚ → Prop}
    {ms : List ℚ} {k : List ℚ}

/-- Equal keys put two times on the same side of each marked endpoint. -/
def key (ms : List ℚ) (t : ℚ) : List ℚ := ms.filter (fun m => decide (m ≤ t))

def gap (D : ℚ → Prop) (ms k : List ℚ) (t : ℚ) : Prop := D t ∧ key ms t = k

theorem same_side {m t u : ℚ} (hm : m ∈ ms) (h : key ms t = key ms u) :
    m ≤ t ↔ m ≤ u := by
  have he : m ∈ key ms t ↔ m ∈ key ms u := by rw [h]
  simpa [key, hm] using he

theorem avoid_key {i : ι} (h : ∀ m ∈ ms, ¬ X.Active i m) {t : ℚ}
    (ht : X.Active i t) : key ms t = key ms (X.start i) := by
  apply List.filter_congr
  intro m hm
  have he : m ≤ t ↔ m ≤ X.start i := by
    refine ⟨fun hmt => ?_, fun hms => hms.trans ht.1⟩
    exact (lt_of_not_ge (fun hsm => h m hm ⟨hsm,hmt.trans_lt ht.2⟩)).le
  simp [he]

theorem marked_touching (hh : ∀ i ∈ B, ∃ m ∈ ms, X.Active i m)
    (hp : ∀ t, (here X B t).card ≤ R) :
    (touching X B (gap D ms k)).card ≤ 2*R := by
  classical
  let S := touching X B (gap D ms k)
  by_cases hn : S.Nonempty
  · have hs : ∀ i ∈ S, ∃ t, gap D ms k t ∧ X.Active i t :=
      fun i hi => (mem_touching.mp hi).2
    let time := fun i => if h : i ∈ S then (hs i h).choose else 0
    have hw (i : ι) (hi : i ∈ S) : gap D ms k (time i) ∧ X.Active i (time i) := by
      simpa only [time, dite_eq_left hi] using (hs i hi).choose_spec
    obtain ⟨l,hl,hlo⟩ := exists_min_image S time hn
    obtain ⟨r,hr,hhi⟩ := exists_max_image S time hn
    have inc : S ⊆ here X B (time l) ∪ here X B (time r) := by
      intro i hi
      have hiB := (mem_touching.mp hi).1
      obtain ⟨m,hm,ha⟩ := hh i hiB
      have ht := hw i hi
      by_cases h : m ≤ time i
      · have hm' := (same_side hm (ht.1.2.trans (hw l hl).1.2.symm)).mp h
        exact mem_union_left _ (mem_filter.mpr
          ⟨hiB,ha.1.trans hm',(hlo i hi).trans_lt ht.2.2⟩)
      · have hm' : time r < m := lt_of_not_ge fun hmr =>
          h ((same_side hm (ht.1.2.trans (hw r hr).1.2.symm)).mpr hmr)
        exact mem_union_right _ (mem_filter.mpr
          ⟨hiB,ht.2.1.trans (hhi i hi),hm'.trans ha.2⟩)
    exact (card_le_card inc).trans ((card_union_le _ _).trans (by
      have := hp (time l)
      have := hp (time r)
      omega))
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

theorem unchanged {i : ι} (hi : i ∈ A)
    (hm : ∀ j ∈ changing X A D, X.start j ∈ ms ∧ X.stop j ∈ ms) :
    i ∉ changing X A (gap D ms k) := by
  intro h
  obtain ⟨ht,hn⟩ := mem_changing.mp h
  obtain ⟨_,u,hu,ha⟩ := mem_touching.mp ht
  have hw : i ∈ changing X A D := mem_changing.mpr
    ⟨mem_touching.mpr ⟨hi,u,hu.1,ha⟩,fun hall => hn (fun t h => hall t h.1)⟩
  obtain ⟨hl,hr⟩ := hm i hw
  apply hn
  intro t ht
  have he := hu.2.trans ht.2.symm
  exact ⟨(same_side hl he).mp ha.1,lt_of_not_ge (fun h => ha.2.not_ge ((same_side hr he).mpr h))⟩

theorem gap_bound [DecidableEq ι] (k : List ℚ)
    (hm : ∀ j ∈ changing X A D, X.start j ∈ ms ∧ X.stop j ∈ ms)
    (hh : ∀ i ∈ B, ∃ m ∈ ms, X.Active i m)
    (hp : ∀ t, (here X B t).card ≤ R) :
    (changing X (A ∪ B) (gap D ms k)).card ≤ 2*R := by
  apply le_trans _ (marked_touching (k := k) (D := D) hh hp)
  apply card_le_card
  intro i hi
  obtain ⟨ht,hn⟩ := mem_changing.mp hi
  obtain ⟨hi',hw⟩ := mem_touching.mp ht
  rcases mem_union.mp hi' with h | h
  · exact False.elim (unchanged (k := k) h hm
      (mem_changing.mpr ⟨mem_touching.mpr ⟨h,hw⟩, hn⟩))
  · exact mem_touching.mpr ⟨h,hw⟩

/-- Add one progress mark and both endpoints of each changing job. -/
noncomputable def marks (X : Instance ι) (D : ℚ → Prop) (A : Finset ι) (u : ℚ) : List ℚ :=
  (insert u (((changing X A D).image X.start) ∪ ((changing X A D).image X.stop))).sort

theorem marks_sorted (X : Instance ι) (D : ℚ → Prop) (A : Finset ι) (u : ℚ) :
    (marks X D A u).Pairwise (· ≤ ·) := by
  unfold marks
  exact Finset.pairwise_sort _ _

theorem marks_progress (X : Instance ι) (D : ℚ → Prop) (A : Finset ι) (u : ℚ) :
    u ∈ marks X D A u := by simp [marks]

theorem marks_endpoints (u : ℚ) (j : ι) (hj : j ∈ changing X A D) :
    X.start j ∈ marks X D A u ∧ X.stop j ∈ marks X D A u := by
  unfold marks
  rw [mem_sort,mem_sort]
  exact ⟨mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hj)),
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hj))⟩

theorem marks_length (u : ℚ) (hv : (changing X A D).card ≤ 2*R) :
    (marks X D A u).length ≤ 1 + 4*R := by
  unfold marks
  rw [length_sort]
  apply le_trans (card_insert_le _ _)
  have h := (card_union_le ((changing X A D).image X.start)
    ((changing X A D).image X.stop)).trans (Nat.add_le_add card_image_le card_image_le)
  omega

end DSA.Box
