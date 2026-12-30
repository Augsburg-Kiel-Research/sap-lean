/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepBook

@[expose] public section

/-! Paths are exactly concatenations of whole tiles with matching boundary vertices. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

namespace Book
open Path.Sweep (Here)
variable {ι α : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (C : Book ι α m)

variable [DecidableEq ι]

theorem finish (i : C.Index) (hi : (C.tiles.get i).dates ≠ []) (s : C.State) :
    (C.program T).finish s (C.row i).steps = C.exitNode i := by
  have hh (ts : List (Fin m)) (s : C.State) (hn : ts ≠ []) :
      (C.program T).finish s (ts.map fun t => (i,t)) = C.exitNode i := by
    induction ts generalizing s with
    | nil => contradiction
    | cons t ts ih =>
      rw [List.map_cons,SlotGraph.finish]
      by_cases he : ts = []
      · subst ts; rfl
      exact ih _ he
  exact hh _ _ hi

theorem encode {s : C.State} {is : List C.Index} (h : C.sequence s.val is) :
    Chains.Decomp (C.program T) C.keep C.row s (C.emit is) is := by
  induction is generalizing s with
  | nil => exact Chains.Decomp.nil (decide_eq_true h)
  | cons i is ih =>
    rw [sequence] at h
    obtain ⟨he,hn,hs⟩ := h
    rw [emit,List.flatMap_cons]
    refine Chains.Decomp.row (Subtype.ext he) ?_ ?_
    · exact fun hz => hn (List.map_eq_nil_iff.mp hz)
    rw [C.finish T i hn]
    exact ih hs

theorem decode_steps {s : C.State} {es : List C.Arc} {is : List C.Index}
    (h : Chains.Decomp (C.program T) C.keep C.row s es is) :
    C.sequence s.val is ∧ C.emit is = es := by
  induction h with
  | nil he => exact ⟨by rw [sequence]; exact of_decide_eq_true he,rfl⟩
  | solo _ hk _ _ => contradiction
  | @row s i es is he hn _ ih =>
    have hn' : (C.tiles.get i).dates ≠ [] :=
      fun h => hn (List.map_eq_nil_iff.mpr h)
    rw [C.finish T i hn'] at ih
    rw [sequence]
    exact ⟨⟨congrArg Subtype.val he,hn',ih.1⟩,by
      rw [emit,List.flatMap_cons]; exact congrArg (_ ++ ·) ih.2⟩

theorem emit_time (is : List C.Index) : (C.emit is).map (C.program T).time = C.timeline is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [show C.emit (i::is) = (C.row i).steps ++ C.emit is from List.flatMap_cons,
      List.map_append,ih]
    simp [row,program,timeline]

omit [DecidableEq ι] in
theorem emit_mem {is : List C.Index} {e : C.Arc} : e ∈ C.emit is ↔
    e.1 ∈ is ∧ e.2 ∈ (C.tiles.get e.1).dates := by
  rcases e with ⟨i,t⟩
  constructor
  · intro he
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp he
    obtain ⟨t',ht,h'⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    exact ⟨hj,ht⟩
  rintro ⟨hi,ht⟩
  exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

theorem pay_zero (es : List C.Arc) : (C.program T).pay es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => exact (zero_add ((C.program T).pay es)).trans ih

end Book

end Scene
end SAP.Quantitative.Saturation
