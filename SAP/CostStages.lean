/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostDates

@[expose] public section

/-! Stable sorting by the start slot, with a second key for the auxiliary transition. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative.Path.Slots
open scoped Low

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {t : ∀ x, Fin (m x)}
    {j : ∀ x, Label (D x).Label (m x)}

theorem HasTab.transform {Z : Type} [Code Z] {f : ∀ x, (D x).Label → A}
    (h : HasTab e D f) {g : A → Z} (hg : Runs id g) :
    HasTab e D (fun x i => g (f x i)) := by
  apply (h.select (fun _ => g) (Runs.slot.call hg.realize)).congr
  intro x
  simp only [Source.tab,List.map_map,Function.comp_def]

theorem HasSchedule.orderedIds (h : HasSchedule e D T)
    (f : ∀ x, Label (D x).Label (m x) → ℚ)
    (hf : HasTab e (fun x => (D x).expanded (T x)) f) :
    HasJobs e (fun x => (D x).expanded (T x))
      (fun x => (Quantitative.Path.Slots.ids (T x)).mergeSort fun i j => decide (f x i ≤ f x j)) := by
  let d := read (fun x => Quantitative.Path.Slots.ids (T x)) e (fun x => ((D x).expanded (T x)).job)
  have hg : HasTab d (fun u => (D u.w).expanded (T u.w)) (fun u => f u.w) := hf.capture
  have hj : HasJob d (fun u => (D u.w).expanded (T u.w)) (fun u => u.item) := Runs.item _ _ _
  exact Scan.sort h.expandIds f (hg.apply hj)

theorem HasSchedule.stages (h : HasSchedule e D T) :
    HasJobs e (fun x => (D x).expanded (T x)) (fun x => SlotGraph.stages (T x)) := by
  have hh := h.key.transform (g := fun n => (n:ℚ)) (Runs.input id).cast
  apply (h.orderedIds _ hh).congr
  intro x
  simp [SlotGraph.stages]

theorem HasSchedule.clock (h : HasSchedule e D T) :
    HasSchedule e (fun x => (D x).expanded (T x)) (fun x => Quantitative.Path.Slots.clock (T x)) := by
  refine ⟨h.expanded,h.times,?_,h.expandFirst,h.expandLast⟩
  have hh := h.expandFirst.transform (g := fun n => -(n:ℚ)) (Runs.input id).cast.neg
  apply (h.orderedIds _ hh).congr
  intro x
  simp [Quantitative.Path.Slots.clock]

variable {k : Ω → ℕ} {B : ∀ x, Board (D x).X (m x) (k x)}

theorem HasBoard.timeslots (h : HasBoard e D B) : HasSchedule e D (fun x => (B x).T) :=
  ⟨h.data,h.times,h.ids,h.first,h.last⟩

theorem HasBoard.expanded (h : HasBoard e D B) :
    HasBoard e (fun x => (D x).expanded (B x).T) (fun x => SlotGraph.board (B x)) :=
  ⟨h.timeslots.expanded,h.times,h.columns,h.timeslots.stages.rev,h.timeslots.expandFirst,
    h.timeslots.expandLast,h.lo,h.width⟩

end SAP.Runtime
