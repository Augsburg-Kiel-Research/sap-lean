/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostLabels

@[expose] public section

/-! Two orders on the same expanded set of jobs. The sweep places all starts before the slot transition. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative.Path.Slots
open scoped Low

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {t : ∀ x, Fin (m x)}
    {j : ∀ x, Label (D x).Label (m x)}

theorem HasSchedule.expandTab (_h : HasSchedule e D T)
    (f : ∀ x, Label (D x).Label (m x) → A)
    (hi : HasTab e D (fun x i => f x (Quantitative.Path.Slots.orig i)))
    (ht : HasColumns e (fun x t => f x (Quantitative.Path.Slots.point t))) :
    HasTab e (fun x => (D x).expanded (T x)) f := by
  apply (hi.append ht).congr
  intro x
  simp only [Source.tab,Source.expanded,Source.longer,List.map_append,List.map_map,Function.comp_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro n hn hk
  simp

theorem HasSchedule.expandFirst (h : HasSchedule e D T) :
    HasTab e (fun x => (D x).expanded (T x)) (fun x => Quantitative.Path.Slots.first (T x)) :=
  h.expandTab _ h.first (h.times.columns (fun _ t => t.val) (Runs.item _ _ _))

theorem HasSchedule.expandLast (h : HasSchedule e D T) :
    HasTab e (fun x => (D x).expanded (T x)) (fun x => Quantitative.Path.Slots.last (T x)) :=
  h.expandTab _ h.last (h.times.columns (fun _ t => t.val) (Runs.item _ _ _))

theorem HasSchedule.key (h : HasSchedule e D T) :
    HasTab e (fun x => (D x).expanded (T x)) (fun x => SlotGraph.key (T x)) := by
  apply h.expandTab
  · apply h.data.tab
    have hc : HasSchedule (read (fun x => (D x).ids) e (fun x => (D x).job))
        (fun u => D u.w) (fun u => T u.w) := h.capture
    exact (Runs.const 2).times (hc.first.apply HasJobs.item)
  · apply h.times.columns
    exact ((Runs.const 2).times (Runs.item _ _ _)).plus (.const 1)

end SAP.Runtime
