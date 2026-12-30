/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepTiles

@[expose] public section

/-! The graph compiler is exact for every list of tiles whose records describe the same placement in the window. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

namespace Book
open Path.Sweep (Here)
variable {ι α : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (C : Book ι α m)

structure Path (is : List C.Index) : Prop where
  sequence : C.sequence C.start is
  time : C.timeline is = C.ts

variable [DecidableEq ι]

structure Represents (L : Scene ι) (is : List C.Index) : Prop where
  physical : L.Physical X C.R
  separate : L.query → L.Separate X
  query : C.query = L.query
  side : C.side = L.a
  high : L.High T C.R C.l C.u (level C.a C.g)
  survey : (C.survey T).Sound T L C.R C.l C.u C.a C.g
  frames : ∀ i ∈ is, ∀ t ∈ (C.tiles.get i).dates,
    ((C.tiles.get i).info t).Good T L C.a C.g t.val ∧
    L.Next T C.R C.u C.a C.g t.val (C.tiles.get i).higher

omit [DecidableEq ι] in
theorem inside_iff {i : ι} : Window.Inside T C.ts i ↔ inside T C.l C.u i := by
  constructor
  · intro h
    let s : Fin m := ⟨_,(T.length i).trans_lt (T.ends _)⟩
    let t : Fin m := ⟨_,T.ends i⟩
    exact ⟨(of_decide_eq_true (List.mem_filter.mp (h s ⟨le_rfl,T.length _⟩)).2).1,
      (of_decide_eq_true (List.mem_filter.mp (h t ⟨T.length _,le_rfl⟩)).2).2⟩
  intro hi t ht
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true
    ⟨hi.1.trans ht.1,ht.2.trans hi.2⟩⟩

variable {T C} {L : Scene ι} {is : List C.Index}

theorem Represents.trace (h : C.Represents T L is) (hp : C.Path is) :
    L.Trace T C.R C.a C.g (C.program T) (C.arrival T) C.ts (C.emit is) := by
  refine ⟨(C.emit_time T is).trans hp.time,h.physical,h.separate,
    ⟨C.l,C.u,C.survey T,fun _ => (C.inside_iff T).mp,h.high,h.survey,?_,?_⟩,?_⟩
  · intro i c
    rw [←h.query]; rfl
  · intro e he
    obtain ⟨hi,ht⟩ := (C.emit_mem).mp he
    obtain ⟨hf,hn⟩ := h.frames e.1 hi e.2 ht
    refine ⟨(C.info e).entry (C.tiles.get e.1).higher,⟨hn,hf.1⟩,?_⟩
    intro i c
    rw [←h.query]; rfl
  intro e he c
  obtain ⟨hi,ht⟩ := (C.emit_mem).mp he
  have hh := (h.frames e.1 hi e.2 ht).1.2 (C.cell c)
  change decide ((C.info e).free X C.side (C.cell c)) = true ↔ _
  rw [decide_eq_true_eq,h.side]
  exact hh

end Book

end Scene
end SAP.Quantitative.Saturation
