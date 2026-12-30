/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSlots
public import SAP.GapSolve

@[expose] public section

/-! Marking the profitable subset of a smaller strip and translating its packings to full-strip coordinates. -/
namespace SAP.Runtime
open Cells


open Quantitative.Cutoff Slit
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {U : ∀ x, Finset (D x).Label}
    {b : ∀ x, Answer (D x).Label} {r : Ω → ℚ}

abbrev Source.crop (D : Source) (U : Finset D.Label) (r : ℚ) (hr : 2*r < D.X.capacity) :
    Source := { D with X := Gap.crop D.X U hr }

abbrev HasSubset (e : Ω → R) (D : Ω → Source) (U : ∀ x, Finset (D x).Label) :=
  HasTab e D (fun x i => decide (i ∈ U x))

theorem HasSubset.crop (h : HasSubset e D U) (hd : HasInput e D) (hw : Runs e r)
    (hr : ∀ x, 2*r x < (D x).X.capacity) :
    HasInput e (fun x => (D x).crop (U x) (r x) (hr x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hs : HasSubset c (fun u => D u.w) (fun u => U u.w) := h.capture
  apply Runs.pair (hd.capacity.sub ((Runs.const 2).mul hw))
  apply hd.tab (fun x => ((D x).crop (U x) (r x) (hr x)).row)
  exact hi.start.pair (hi.stop.pair (hi.height.pair ((HasTab.apply hs hi).branch hi.profit (.const 0))))

theorem HasSubset.restore (h : HasSubset e D U) (hd : HasInput e D) (hw : Runs e r)
    (hb : HasAnswer e D b) :
    HasAnswer e D (fun x => Gap.restore (U x) (r x) (b x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hs : HasSubset c (fun u => D u.w) (fun u => U u.w) := h.capture
  have ha : HasAnswer c (fun u => D u.w) (fun u => b u.w) := hb.capture
  unfold HasAnswer Source.answer
  apply hd.tab
  apply Runs.pair
  · apply ((ha.mark hi).conj (HasTab.apply hs hi)).congr
    intro u
    simp [Gap.restore]
  · exact hw.capture.add (ha.addr hi)

end SAP.Runtime
