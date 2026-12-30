/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import DSA.BoxStrips

@[expose] public section

/-!
# Boxing a family of requests through one slot

This specializes the alternating strips algorithm to half-open rational
lifetimes. The ordinary boxes have the exact temporal hulls of their members.
A member's position within its box fixes its internal address once and for all.
-/

namespace DSA.Box

variable {ι : Type} (X : Instance ι)

/-- Increasing start order, with the input order breaking ties. -/
def byStart : Order ι where
  sort xs := xs.mergeSort fun i j => decide (X.start i ≤ X.start j)
  perm xs := List.mergeSort_perm xs _

/-- Decreasing finish order, with the input order breaking ties. -/
def byStop : Order ι where
  sort xs := xs.mergeSort fun i j => decide (X.stop j ≤ X.stop i)
  perm xs := List.mergeSort_perm xs _

theorem byStart_initial (t : ℚ) :
    (byStart X).initial (fun i => decide (X.start i ≤ t)) := by
  intro xs
  apply List.Pairwise.imp _ (List.pairwise_mergeSort
    (le := fun i j => decide (X.start i ≤ X.start j)) _ _ xs)
  · intro i j h hp
    exact decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true hp))
  · intro i j k hij hjk
    exact decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
  · intro i j
    simp [le_total]

theorem byStop_initial (t : ℚ) :
    (byStop X).initial (fun i => decide (t < X.stop i)) := by
  intro xs
  apply List.Pairwise.imp _ (List.pairwise_mergeSort
    (le := fun i j => decide (X.stop j ≤ X.stop i)) _ _ xs)
  · intro i j h hp
    exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hp) (of_decide_eq_true h))
  · intro i j k hij hjk
    exact decide_eq_true (le_trans (of_decide_eq_true hjk) (of_decide_eq_true hij))
  · intro i j
    simp [le_total]

def active (t : ℚ) (i : ι) : Bool := decide (X.Active i t)

/-- Test membership in the half-open interval from the minimum start to
the maximum stop. Empty boxes are inactive. -/
def hull (t : ℚ) (xs : List ι) : Bool :=
  xs.any (fun i => decide (X.start i ≤ t)) && xs.any (fun i => decide (t < X.stop i))

theorem hull_iff (t : ℚ) (xs : List ι) :
    hull X t xs = true ↔ (∃ i ∈ xs, X.start i ≤ t) ∧ (∃ j ∈ xs, t < X.stop j) := by
  simp [hull, List.any_eq_true]

theorem hull_contains {t : ℚ} {xs : List ι} {i : ι} (hi : i ∈ xs) (ha : X.Active i t) :
    hull X t xs = true :=
  (hull_iff _ _ _).mpr ⟨⟨i,hi,ha.1⟩,⟨i,hi,ha.2⟩⟩

/-- In a cohort there is no hole in the union of lifetimes. -/
theorem hull_active {c : ℚ} {xs : List ι} (hc : ∀ i ∈ xs, X.Active i c) (t : ℚ) :
    hull X t xs = xs.any (active X t) := by
  apply Bool.eq_iff_iff.mpr
  rw [hull_iff, List.any_eq_true]
  constructor
  · rintro ⟨⟨i,hi,hit⟩,⟨j,hj,hjt⟩⟩
    rcases le_total t c with ht | ht
    · exact ⟨i,hi,decide_eq_true ⟨hit, ht.trans_lt (hc i hi).2⟩⟩
    · exact ⟨j,hj,decide_eq_true ⟨(hc j hj).1.trans ht, hjt⟩⟩
  · rintro ⟨i,hi,ha⟩
    have h : X.Active i t := of_decide_eq_true ha
    exact ⟨⟨i,hi,h.1⟩,⟨i,hi,h.2⟩⟩

/-- The order which exposes the active prefix depends only on the side
of the common point used for the query. -/
theorem initial_query {c : ℚ} {xs : List ι} (hc : ∀ i ∈ xs, X.Active i c) (t : ℚ) :
    ∃ p, ((byStart X).initial p ∨ (byStop X).initial p) ∧
      ∀ i ∈ xs, p i = active X t i := by
  rcases le_total t c with ht | ht
  · refine ⟨_, Or.inl (byStart_initial X t), ?_⟩
    intro i hi
    simp [active, Instance.Active, ht.trans_lt (hc i hi).2]
  · refine ⟨_, Or.inr (byStop_initial X t), ?_⟩
    intro i hi
    simp [active, Instance.Active, (hc i hi).1.trans ht]

def cohort (b s : ℕ) (xs : List ι) : Cohort ι := group b s (byStart X) (byStop X) xs

def committed (b : ℕ) (t : ℚ) (bs : List (List ι)) : ℕ := b * units (hull X t) bs

theorem cohort_rows {b s : ℕ} (hb : 0 < b) (hs : 0 < s) {c : ℚ} {xs : List ι}
    (hc : ∀ i ∈ xs, X.Active i c) (t : ℚ) :
    s * (committed X b t (cohort X b s xs).ordinary +
        units (active X t) (cohort X b s xs).residual) ≤
      (s+2) * units (active X t) xs := by
  obtain ⟨p,hp,he⟩ := initial_query X hc t
  let g := cohort X b s xs
  have hp₁ : (g.residual ++ g.ordinary.flatten).Perm xs :=
    group_perm hb hs (byStart X) (byStop X) xs
  have hr : units p g.residual = units (active X t) g.residual :=
    congrArg List.length (List.filter_congr
      (fun i hi => he i (hp₁.mem_iff.mp (List.mem_append_left _ hi))))
  have hx : units p xs = units (active X t) xs :=
    congrArg List.length (List.filter_congr he)
  have ho : rows b p g.ordinary = committed X b t g.ordinary := by
    unfold rows committed units
    apply congrArg (b * ·)
    apply congrArg List.length
    apply List.filter_congr
    intro ys hy
    have hm : ∀ i ∈ ys, i ∈ xs := fun i hi =>
      hp₁.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨ys,hy,hi⟩))
    rw [hull_active X (c := c) (fun i hi => hc i (hm i hi))]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun i => and_congr_right fun hi => by rw [he i (hm i hi)]
  change s * (committed X b t g.ordinary + units (active X t) g.residual) ≤ _
  rw [← ho, ← hr, ← hx]
  exact group_rows hb hs (byStart X) (byStop X) p hp xs

/-- Indexing by position makes the row chosen for a member explicit. -/
def batchInstance (ys : List ι) : Instance (Fin ys.length) where
  start i := X.start (ys.get i)
  stop i := X.stop (ys.get i)
  height i := X.height (ys.get i)
  valid i := X.valid (ys.get i)
  pos i := X.pos (ys.get i)

theorem batch_fits {b : ℕ} {ys : List ι} (hlen : ys.length ≤ b)
    (hu : ∀ i ∈ ys, X.height i ≤ 1) :
    (batchInstance X ys).Fits (fun i => (i.val : ℝ)) b := by
  have ht (i : Fin ys.length) :
      (i.val : ℝ) + (batchInstance X ys).height i ≤ (i.val : ℝ) + 1 := by
    apply add_le_add_right
    have h := hu _ (List.get_mem ys i)
    change (X.height _ : ℝ) ≤ 1
    exact_mod_cast h
  refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    apply (ht i).trans
    exact_mod_cast (show i.val + 1 ≤ b by omega)
  · intro i j h _
    rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun he => h (Fin.ext he)) with hij | hij
    · left
      apply (ht i).trans
      exact_mod_cast Nat.succ_le_of_lt hij
    · right
      apply (ht j).trans
      exact_mod_cast Nat.succ_le_of_lt hij

end DSA.Box
