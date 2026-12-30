/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBand
public import SAP.CellsTimeWeave

@[expose] public section

/-! The final pass optimizes the full-height marks and reads the stored gaps. -/
namespace SAP.Runtime
open Cells


open Tiny
set_option synthInstance.maxSize 512

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}

abbrev Source.zeroBoard (D : Source) {m : ℕ} (T : Schedule D.X m) : Board D.X m 0 where
  T := T
  grid := []
  permit := fun _ _ => false
  lo := fun _ => 0
  width := fun _ => 0

abbrev Source.zeroMarks (D : Source) {m : ℕ} (T : Schedule D.X m) (H : Layer.Table D.Label) :
    MarkSheet (Job × ℕ) where
  D := D
  m := m
  k := 0
  B := D.zeroBoard T
  J := Layer.Mark D.Label
  name := D.token
  M := Layer.zero T H

theorem HasSchedule.zeroMarks (h : HasSchedule e D T) (ht : HasEntries e D H) :
    HasMarks e (fun x => (D x).zeroMarks (T x) (H x)) := by
  refine ⟨⟨h.data,h.times,⟨0,fun _ => rfl⟩,h.ids,h.first,h.last,?_,?_⟩,h.tokens,?_,?_,?_⟩
  · apply (Runs.const 0).columns
    exact .const 0
  · apply (Runs.const 0).columns
    exact .const 0
  · intro Γ S _ p t he j hj
    have hc := h.base p he
    have hm : HasToken t (fun x => D (p x)) j := hj
    exact ⟨hm.job,(hm.job.room hc.data).equal (.const 0),
      (Runs.const 0).columns (fun _ _ => false) (.const false),hm.job.profit⟩
  · intro Γ S _ p t he i hi
    exact .const false
  · intro Γ S _ p t he v w hv hw
    exact (h.base p he).credit (v := v) (w := w) (ht.base p he)
      (.const 0) (h.times.base (p := p) he) hv hw

theorem HasSchedule.finish (h : HasSchedule e D T) (ht : HasEntries e D H) :
    HasAnswer e D (fun x => Layer.finish (T x) (H x)) := by
  let P := fun x => (D x).zeroMarks (T x) (H x)
  have hn := (h.zeroMarks ht).net
  have hw := hn.best h.ids.rev hn.start
  have hs : HasTokens e D (fun x => Layer.finalMarks (T x) (H x)) :=
    MarkSheet.selected (P := P) hw
  exact h.weave ht (.const 0) h.times hs

end SAP.Runtime
