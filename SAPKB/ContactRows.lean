/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Fiber
public import SAP.CellsFixedPath

@[expose] public section

namespace SAP.Contact.Grid
open Finset Cells.Fixed
open scoped Classical
variable {α : Type} [Fintype α] (X : Instance α) (s : Finset α) (y : α → ℝ)

noncomputable def row (i : α) : ℤ := ((s.filter (fun j => y j < y i)).card:ℤ)+2
def first (i : α) : ℤ := (rank X (X.start i):ℤ)+1
def last (i : α) : ℤ := rank X (X.stop i)

theorem before (i j : α) : first X i ≤ last X j ↔ X.start i < X.stop j := by
  rw [← rank_lt X i]
  unfold first last
  omega

omit [Fintype α] in
theorem row_lt {i j : α} (hi : i ∈ s) : row s y i < row s y j ↔ y i < y j := by
  have cmp (i j : α) (h : y i ≤ y j) :
      s.filter (fun k => y k < y i) ⊆ s.filter (fun k => y k < y j) :=
    fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le h⟩
  simp only [row,add_lt_add_iff_right,Nat.cast_lt]
  constructor
  · intro h
    exact lt_of_not_ge (fun e => h.not_ge (card_le_card (cmp _ _ e)))
  · intro h
    exact card_lt_card ⟨cmp _ _ h.le,fun sub =>
      lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,h⟩))).2⟩

variable {X s y}

theorem separate (hy : X.Fits s y) {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    (lt : row s y i < row s y j) {x : ℤ}
    (a : first X i ≤ x ∧ x ≤ last X i) (b : first X j ≤ x ∧ x ≤ last X j) :
    y i + X.height i ≤ y j := by
  have e := (row_lt s y hi).mp lt
  have meet : X.Meet i j := ⟨(before X i j).mp (a.1.trans b.2),(before X j i).mp (b.1.trans a.2)⟩
  exact (hy.sep _ hi _ hj (fun h => e.ne (congrArg y h)) meet).resolve_right
    (not_le_of_gt (e.trans (lt_add_of_pos_right _ (X.height_pos _))))

noncomputable def rows (hy : X.Fits s y) : Rows (Option ↥s) where
  a := (Fintype.card α:ℤ)+1
  b := (s.card:ℤ)+2
  ha := by omega
  hb := by omega
  l := fun i => i.elim 1 (fun j => first X j)
  r := fun i => i.elim ((Fintype.card α:ℤ)+1) (fun j => last X j)
  y := fun i => i.elim 1 (fun j => row s y j)
  bounds := by
    rintro (_|i)
    · simp [Option.elim]; omega
    · change 1 ≤ first X i ∧ first X i ≤ last X i ∧
        last X i ≤ (Fintype.card α:ℤ)+1 ∧ 1 ≤ row s y i ∧ row s y i ≤ (s.card:ℤ)+2
      refine ⟨?_,(before X _ _).mpr (X.valid _),?_,?_,?_⟩
      · unfold first; omega
      · have : rank X (X.stop i) ≤ Fintype.card α := card_le_univ _
        unfold last; omega
      · unfold row; omega
      · have := card_filter_le s (fun j => y j < y i)
        unfold row; omega
  bottom := ⟨none,rfl,rfl,rfl⟩
  inj := by
    rintro (_|i) (_|j) x ai bi aj bj eq
    · rfl
    · change 1 = row s y j at eq; unfold row at eq; omega
    · change row s y i = 1 at eq; unfold row at eq; omega
    · change row s y i = row s y j at eq
      have meet : X.Meet i j := ⟨(before X i j).mp (ai.trans bj),(before X j i).mp (aj.trans bi)⟩
      by_cases h : i.val = j.val
      · rw [Subtype.ext h]
      rcases hy.sep _ i.property _ j.property h meet with e|e
      · exact (not_lt_of_ge eq.ge ((row_lt s y i.property).mpr
          ((lt_add_of_pos_right _ (X.height_pos i)).trans_le e))).elim
      · exact (not_lt_of_ge eq.le ((row_lt s y j.property).mpr
          ((lt_add_of_pos_right _ (X.height_pos j)).trans_le e))).elim

end SAP.Contact.Grid
