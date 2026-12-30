/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRows

@[expose] public section

/-!
# Computing the marks for fixed rows

The number of marks intersecting a task is a finite cardinality. The first
index and this count determine the full interval of intersected marks,
even if the list has repeated points or the interval is empty.
-/
namespace SAP.Quantitative.Shifts

open Finset

variable {ι : Type} (X : Instance ι) (n : ℕ) (point : ℕ → ℚ)

def indices (i : ι) := (range n).filter (fun k => X.Active i (point k))

def first (i : ι) := if h : (indices X n point i).Nonempty then
  (indices X n point i).min' h else 0

def countMarks (i : ι) := (indices X n point i).card

variable {X n point} {all : Finset ι}

theorem mem_indices (hm : Monotone point) {i : ι} (hi : X.stop i ≤ point n) (k : ℕ) :
    k ∈ indices X n point i ↔ X.Active i (point k) := by
  refine ⟨fun h => (mem_filter.mp h).2,fun ha => mem_filter.mpr ⟨mem_range.mpr ?_,ha⟩⟩
  exact lt_of_not_ge (fun h => ha.2.not_ge (hi.trans (hm h)))

theorem marks_spec (hm : Monotone point) (hi : ∀ i ∈ all, X.stop i ≤ point n) :
    Marked X all (first X n point) (countMarks X n point) point := by
  refine ⟨hm,?_⟩
  intro i hit k
  let t := indices X n point i
  have he (j : ℕ) : j ∈ t ↔ X.Active i (point j) := mem_indices hm (hi i hit) j
  rw [← he k]
  by_cases hn : t.Nonempty
  · let a := t.min' hn
    let b := t.max' hn
    have ha := he a |>.mp (t.min'_mem hn)
    have hb := he b |>.mp (t.max'_mem hn)
    have hab : a ≤ b := t.min'_le _ (t.max'_mem hn)
    have hspan (j : ℕ) : j ∈ t ↔ a ≤ j ∧ j ≤ b := by
      refine ⟨fun hj => ⟨t.min'_le j hj,t.le_max' j hj⟩,fun hj => (he j).mpr ?_⟩
      exact ⟨ha.1.trans (hm hj.1),(hm hj.2).trans_lt hb.2⟩
    have hcard : t.card = b+1-a := by
      rw [← card_range (b+1-a)]
      refine card_bij (fun j _ => j-a) ?_ ?_ ?_
      · intro j hj
        have := (hspan j).mp hj
        exact mem_range.mpr (by omega)
      · intro j hj k hk heq
        have := (hspan j).mp hj
        have := (hspan k).mp hk
        omega
      · intro j hj
        have := mem_range.mp hj
        exact ⟨j+a,(hspan _).mpr (by omega),by omega⟩
    have hf : first X n point i = a := dite_eq_left hn
    rw [hspan,hf]
    change _ ↔ a ≤ k ∧ k < a+t.card
    omega
  · have hcard : countMarks X n point i = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    rw [not_nonempty_iff_eq_empty.mp hn,hcard]
    simp

def finalPoint (X : Instance ι) (all : Finset ι) (times : List ℚ) : ℚ :=
  (insert 0 (times.toFinset ∪ all.image X.stop)).max' (insert_nonempty _ _)

def points (X : Instance ι) (all : Finset ι) (times : List ℚ) (k : ℕ) :=
  if h : k < times.length then times[k] else finalPoint X all times

theorem points_mono {times : List ℚ} (h : times.SortedLE) :
    Monotone (points X all times) := by
  intro i j hij
  by_cases hj : j < times.length
  · have hi := hij.trans_lt hj
    rw [points,points,dite_eq_left hi,dite_eq_left hj]
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp h) i j hi hj hlt
  · rw [points,points,dite_eq_right hj]
    split
    next hi =>
      exact le_max' _ _ (mem_insert_of_mem
        (mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hi))))
    next => exact le_rfl

theorem list_marks (X : Instance ι) (all : Finset ι) {times : List ℚ} (h : times.SortedLE) :
    let p := points X all times
    Marked X all (first X times.length p) (countMarks X times.length p) p := by
  refine marks_spec (points_mono h) ?_
  intro i hi
  rw [points,dite_eq_right (lt_irrefl _)]
  exact le_max' _ _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem X.stop hi)))

end SAP.Quantitative.Shifts

namespace SAP.Quantitative.Rows
open Finset Shifts

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {rows : Answer ι} {all s : Finset ι} {times : List ℚ} {y : ι → ℝ}

/-- The fixed-row trial over all shifts at the seven scales. Only the list
of mark times, the eligible input tasks and the two rows are given. -/
def solve (X : Instance ι) (rows : Answer ι) (all : Finset ι) (times : List ℚ) : Answer ι :=
  let p := points X all times
  trial 7 X rows all (first X times.length p) (countMarks X times.length p)

theorem solve_valid (hr : X.Valid rows) (hd : Disjoint rows.tasks all) (ht : times.SortedLE) :
    X.Valid (solve X rows all times) :=
  (trial_valid hr hd (list_marks X all ht) 7).1

theorem solve_gain (hr : Flush X rows) (hd : Disjoint rows.tasks all) (ht : times.SortedLE)
    (hs : s ⊆ all) (hy : X.Fits s y)
    (sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j)
    (touches : ι → ℕ) (hm : ∀ i ∈ s,
      let m := (indices X times.length (points X all times) i).card
      1 ≤ m ∧ m ≤ 2*touches i)
    {scale : ℝ} (hsc : 0 ≤ scale)
    (hp : 98/100 ≤ scale*(X.value s:ℝ))
    (hk : scale*moment s (fun i => (X.profit i : ℝ)) touches ≤ 9) :
    scale*(X.value rows.tasks:ℝ) + 29/1000 < scale*(X.value (solve X rows all times).tasks:ℝ) :=
  trial_gain (n := 7) le_rfl hr hd (list_marks X all ht) hs hy sep touches hm hsc hp hk

end SAP.Quantitative.Rows
