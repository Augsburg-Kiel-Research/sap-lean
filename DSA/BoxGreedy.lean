/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxUnit

@[expose] public section

/-!
# Executable interval coloring with forbidden rows

The free-row search is bounded by the current list size, independently of
the numerical values of the heights and of any requested capacity.
-/

namespace DSA.Box.Algorithm
open Finset

theorem unused (A : Finset ℕ) : (range (A.card+1) \ A).Nonempty := by
  obtain ⟨i,hi,h⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (range (A.card+1)).card by simp)
  exact ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩

def fresh (A : Finset ℕ) := (range (A.card+1) \ A).min' (unused A)

theorem fresh_le (A : Finset ℕ) : fresh A ≤ A.card :=
  Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp (min'_mem _ (unused A))).1)

theorem fresh_free (A : Finset ℕ) : fresh A ∉ A :=
  (mem_sdiff.mp (min'_mem _ (unused A))).2

variable {ι : Type} [DecidableEq ι] (X : Instance ι)

/-- Innermost loop, using the order with the latest arrival first. -/
def paint (F : Finset ℕ) : List ι → ι → ℕ
  | [] => fun _ => 0
  | i :: xs =>
    let c := paint F xs
    if i ∈ xs then c else
      let r := fresh (F ∪ (here X xs.toFinset (X.start i)).image c)
      fun j => if j = i then r else c j

def color (F : Finset ℕ) (xs : List ι) : ι → ℕ :=
  paint X F (xs.mergeSort (fun i j => decide (X.start j ≤ X.start i)))

structure Proper (F : Finset ℕ) (k : ℕ) (s : Finset ι) (c : ι → ℕ) : Prop where
  free : ∀ i ∈ s, c i ∉ F
  bound : ∀ i ∈ s, c i < F.card + k
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j → c i ≠ c j

variable {X} {F : Finset ℕ} {k : ℕ} {xs : List ι}

theorem paint_spec (h : xs.Pairwise (fun i j => X.start j ≤ X.start i))
    (hk : ∀ t, (here X xs.toFinset t).card ≤ k) :
    Proper X F k xs.toFinset (paint X F xs) := by
  induction xs with
  | nil => constructor <;> simp
  | cons i xs ih =>
    rw [List.pairwise_cons] at h
    rw [List.toFinset_cons] at hk ⊢
    have hc := ih h.2 (fun t => (card_le_card (here_mono (subset_insert _ _) t)).trans (hk t))
    rw [paint]
    by_cases hi : i ∈ xs
    · rw [ite_eq_left hi,insert_eq_of_mem (List.mem_toFinset.mpr hi)]
      exact hc
    rw [ite_eq_right hi]
    let c := paint X F xs
    let B := here X xs.toFinset (X.start i)
    let A := F ∪ B.image c
    let r := fresh A
    have hr : r ∉ A := fresh_free A
    have lt : B ⊂ here X (insert i xs.toFinset) (X.start i) := by
      apply (ssubset_iff_of_subset (here_mono (subset_insert _ _) _)).mpr
      exact ⟨i,mem_filter.mpr ⟨mem_insert_self _ _,X.active_start i⟩,
        fun hi' => hi (List.mem_toFinset.mp (mem_filter.mp hi').1)⟩
    have bound : r < F.card + k :=
      (fresh_le A).trans_lt ((card_union_le _ _).trans_lt
        (Nat.add_lt_add_left (card_image_le.trans_lt
          ((card_lt_card lt).trans_le (hk (X.start i)))) _))
    have cross (j : ι) (hj : j ∈ xs.toFinset) (hm : X.Meet i j) : c j ≠ r := by
      have hb : j ∈ B := mem_filter.mpr ⟨hj,h.1 _ (List.mem_toFinset.mp hj),hm.1⟩
      exact fun he => hr (mem_union_right _ (mem_image.mpr ⟨j,hb,he⟩))
    change Proper X F k _ (fun j => if j = i then r else c j)
    constructor
    · intro j hj
      split
      · exact fun h => hr (mem_union_left _ h)
      · exact hc.free j ((mem_insert.mp hj).resolve_left (by assumption))
    · intro j hj
      split
      · exact bound
      · exact hc.bound j ((mem_insert.mp hj).resolve_left (by assumption))
    · intro j hj l hl hn hm
      by_cases hj' : j = i
      · subst j
        simpa [hn.symm] using (cross _ ((mem_insert.mp hl).resolve_left hn.symm) hm).symm
      by_cases hl' : l = i
      · subst l
        simpa [hj'] using cross _ ((mem_insert.mp hj).resolve_left hj') (X.meet_symm hm)
      simpa [hj',hl',c] using hc.sep j ((mem_insert.mp hj).resolve_left hj') l
        ((mem_insert.mp hl).resolve_left hl') hn hm

theorem color_spec (F : Finset ℕ) (hk : ∀ t, (here X xs.toFinset t).card ≤ k) :
    Proper X F k xs.toFinset (color X F xs) := by
  let ord := fun i j => decide (X.start j ≤ X.start i)
  have he : (xs.mergeSort ord).toFinset = xs.toFinset := by ext; simp
  unfold color
  rw [← he] at hk ⊢
  apply paint_spec _ hk
  apply List.Pairwise.imp _ (List.pairwise_mergeSort (le := ord) _ _ xs)
  · intro i j; exact fun h => of_decide_eq_true h
  · intro i j k hij hjk
    exact decide_eq_true (le_trans (of_decide_eq_true hjk) (of_decide_eq_true hij))
  · intro i j
    simp [ord,le_total]

end DSA.Box.Algorithm
