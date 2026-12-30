/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeEdge
public import SAP.QuantitativeRows

@[expose] public section

/-!
# Moving the two rows to the edges

Medium tasks closer to one edge than their height cannot overlap in
time on that edge. Moving them flush retains every task from the
comparison that was separated from both edges.
-/
noncomputable section
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (u : ℝ)

def push : Answer ι :=
  ⟨s,fun i => if y i < u then 0 else X.capacity - X.height i⟩

structure NearEdges : Prop where
  fits : X.Fits s y
  tall : ∀ i ∈ s, u < X.height i
  edge : ∀ i ∈ s, ¬ Interior X y u i

namespace NearEdges
variable {X s y u} (h : NearEdges X s y u)
include h

theorem upper_side {i : ι} (hi : i ∈ s) (hv : ¬ y i < u) :
    (X.capacity:ℝ) - u < y i + X.height i :=
  lt_of_not_ge (fun hh => h.edge i hi ⟨le_of_not_gt hv,hh⟩)

theorem opposite {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ho : y i + X.height i ≤ y j) :
    y i < u ∧ ¬ y j < u := by
  constructor
  · by_contra hn
    linarith only [h.upper_side hi hn,ho,h.tall j hj,h.fits.top j hj]
  · linarith only [h.tall i hi,h.fits.bottom i hi,ho]

theorem same_row {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (he : y i < u ↔ y j < u) : ¬ X.Meet i j := by
  intro hm
  rcases h.fits.sep i hi j hj hne hm with ho | ho
  · obtain ⟨ha,hb⟩ := h.opposite hi hj ho
    exact hb (he.mp ha)
  · obtain ⟨ha,hb⟩ := h.opposite hj hi ho
    exact hb (he.mpr ha)

theorem flush : Flush X (push X s y u) := by
  have above (i : ι) (hi : i ∈ s) :
      0 ≤ (push X s y u).addr i ∧ (push X s y u).addr i + X.height i ≤ X.capacity := by
    have hh := h.fits.height i hi
    simp only [push]
    split <;> constructor <;> linarith
  have ordered (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hm : X.Meet i j)
      (ho : y i + X.height i ≤ y j) :
      ((push X s y u).addr i:ℝ) + X.height i ≤ (push X s y u).addr j := by
    obtain ⟨hl,hr⟩ := h.opposite hi hj ho
    simp only [push,ite_eq_left hl,ite_eq_right hr,Rat.cast_zero,zero_add]
    exact Rat.cast_le.mpr (le_sub_iff_add_le.mpr (h.fits.pair hi hj hne hm))
  refine ⟨⟨fun i hi => Rat.cast_nonneg.mpr (above i hi).1,?_,?_⟩,?_⟩
  · intro i hi
    rw [← Rat.cast_add]
    exact Rat.cast_le.mpr (above i hi).2
  · intro i hi j hj ne hm
    exact (h.fits.sep i hi j hj ne hm).imp
      (ordered i j hi hj ne hm) (ordered j i hj hi ne.symm (X.meet_symm hm))
  · intro i _
    simp only [push]
    split
    · exact Or.inl rfl
    · exact Or.inr (sub_add_cancel _ _)

theorem keep_inside {i j : ι} (hi : Interior X y u i) (hj : j ∈ s)
    (sep : y j + X.height j ≤ y i ∨ y i + X.height i ≤ y j) :
    ((push X s y u).addr j : ℝ) + X.height j ≤ y i ∨
      y i + X.height i ≤ (push X s y u).addr j := by
  simp only [push]
  split
  next hlow =>
    rw [Rat.cast_zero]
    left
    rcases sep with hsep | hsep
    · linarith only [hsep,h.fits.bottom j hj]
    · linarith only [hsep,hi.1,hlow,X.height_pos i]
  next hhigh =>
    rw [Rat.cast_sub]
    right
    rcases sep with hsep | hsep
    · linarith only [hsep,h.upper_side hj hhigh,hi.2,X.height_pos i]
    · linarith only [hsep,h.fits.top j hj]

end NearEdges
end SAP.Quantitative.Rows

namespace SAP.Quantitative.Cutoff
open Finset Rows

variable {ι : Type} (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)

def rowSet := (classes X k s).M.filter (fun i => ¬ Interior X y (edgeWidth X k) i)

def pushed := push X (rowSet X k s y) y (edgeWidth X k)

theorem row_mem {i : ι} (hi : i ∈ rowSet X k s y) :
    i ∈ s ∧ D k * X.capacity ≤ X.height i :=
  ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1,
   (mem_filter.mp (mem_filter.mp hi).1).2⟩

theorem row_near (hy : X.Fits s y) : NearEdges X (rowSet X k s y) y (edgeWidth X k) := by
  refine ⟨hy.restrict (fun i hi => (row_mem X k s y hi).1),?_,fun i hi => (mem_filter.mp hi).2⟩
  intro i hi
  have hh : ((D k * X.capacity:ℚ):ℝ) ≤ X.height i :=
    Rat.cast_le.mpr (row_mem X k s y hi).2
  unfold edgeWidth
  linarith only [hh,X.height_pos i]

theorem row_flush (hy : X.Fits s y) : Flush X (pushed X k s y) := (row_near X k s y hy).flush

theorem row_value : X.value (inside X k s y) + X.value (pushed X k s y).tasks =
    X.value (classes X k s).M :=
  sum_filter_add_sum_filter_not _ _ _

theorem row_separation (hy : X.Fits s y) {i j : ι} (hi : i ∈ s)
    (hint : Interior X y (edgeWidth X k) i) (hj : j ∈ (pushed X k s y).tasks)
    (ne : i ≠ j) (hm : X.Meet i j) :
    ((pushed X k s y).addr j:ℝ) + X.height j ≤ y i ∨
      y i + X.height i ≤ (pushed X k s y).addr j :=
  (row_near X k s y hy).keep_inside hint hj
    (hy.sep j (row_mem X k s y hj).1 i hi ne.symm (X.meet_symm hm))

theorem two_rows [Fintype ι] [DecidableEq ι]
    (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (all : ∀ i, i ∈ ids) (outputs : List (Answer ι))
    (solve : ∀ a x, Benchmark X k ids a x → ∃ z ∈ outputs,
      X.value a.tasks + (1-11*η)*Cells.fractionalValue X x ≤ X.value z.tasks)
    (hn : ((classes X k s).mass hp).Near)
    (low : ∀ a, Covers X s outputs a → a ≤ 2+b) :
    Flush X (pushed X k s y) ∧ ((classes X k s).mass hp).M - 6*b ≤
      3 * (X.value (pushed X k s y).tasks:ℝ) / X.value s := by
  refine ⟨row_flush X k s y hy,?_⟩
  have hl := inside_loss X k s y h hy hp ids all outputs solve hn low
  have he : bonus X k s y + 3 * (X.value (pushed X k s y).tasks:ℝ) / X.value s =
      ((classes X k s).mass hp).M := by
    rw [bonus,← add_div,← mul_add,← Rat.cast_add,row_value]
    rfl
  linarith only [hl,he]

end SAP.Quantitative.Cutoff
