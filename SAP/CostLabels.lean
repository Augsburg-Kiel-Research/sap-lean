/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostExpand

@[expose] public section

/-! Encoding real jobs and zero-profit auxiliary jobs at their compressed slot coordinates. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative.Path.Slots
open scoped Low

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {t : ∀ x, Fin (m x)}
    {j : ∀ x, Label (D x).Label (m x)}

theorem HasSchedule.orig (h : HasSchedule e D T) (hi : HasJob e D i) :
    HasJob e (fun x => (D x).expanded (T x)) (fun x => Quantitative.Path.Slots.orig (i x)) := by
  have ht := ((h.first.apply hi).cast.pair
    ((((h.last.apply hi).plus (.const 1)).cast).pair (hi.height.pair hi.profit)))
  exact ht.pair (hi.index.congr fun x => ((D x).real_index (T x) (i x)).symm)

theorem HasSchedule.point (h : HasSchedule e D T) (ht : Runs e (fun x => (t x).val)) :
    HasJob e (fun x => (D x).expanded (T x)) (fun x => Quantitative.Path.Slots.point (t x)) := by
  have hv := ht.cast.pair (((ht.plus (.const 1)).cast).pair
    ((Runs.const (1:ℚ)).pair (Runs.const (0:ℚ))))
  exact hv.pair ((h.data.num.plus ht).congr fun x => ((D x).slot_index (T x) (t x)).symm)

theorem HasSchedule.originals (h : HasSchedule e D T) {l : ∀ x, List (D x).Label}
    (hl : HasJobs e D l) :
    HasJobs e (fun x => (D x).expanded (T x)) (fun x => (l x).map Quantitative.Path.Slots.orig) := by
  let d := read l e (fun x => (D x).job)
  have hc : HasSchedule d (fun u => D u.w) (fun u => T u.w) := h.capture
  apply Scan.mapTo hl
  exact hc.orig HasJobs.item

theorem HasSchedule.points (h : HasSchedule e D T) :
    HasJobs e (fun x => (D x).expanded (T x)) (fun x => (List.finRange (m x)).map Quantitative.Path.Slots.point) := by
  let d := read (fun x => List.finRange (m x)) e (fun _ a => a.val)
  have hc : HasSchedule d (fun u => D u.w) (fun u => T u.w) := h.capture
  apply Scan.mapTo h.times.finRange
  exact hc.point (t := fun u => u.item) (Runs.item _ _ _)

theorem HasSchedule.expandIds (h : HasSchedule e D T) :
    HasJobs e (fun x => (D x).expanded (T x)) (fun x => Quantitative.Path.Slots.ids (T x)) :=
  Scan.append (h.originals h.ids) h.points

theorem HasSchedule.expanded (h : HasSchedule e D T) :
    HasInput e (fun x => (D x).expanded (T x)) := by
  have hi := Scan.append (h.originals h.data.ids) h.points
  exact h.data.capacity.pair (Scan.map hi (fun x => ((D x).expanded (T x)).row)
    (Runs.item _ _ _).fst)

end SAP.Runtime
