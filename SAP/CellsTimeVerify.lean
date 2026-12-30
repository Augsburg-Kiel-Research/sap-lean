/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeFill

@[expose] public section

/-! Merging explicit and boxed answers and checking every pair using rational comparisons. -/
namespace SAP.Runtime
open Cells


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {a b : ∀ x, Answer (D x).Label} {i j : ∀ x, (D x).Label}

theorem HasAnswer.combine (h : HasAnswer e D a) (k : HasAnswer e D b) (hd : HasInput e D) :
    HasAnswer e D (fun x => Cells.combine (a x) (b x).tasks (b x).addr) := by
  let r := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hi : HasJob r (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have ha : HasAnswer r (fun u => D u.w) (fun u => a u.w) := h.capture
  have hb : HasAnswer r (fun u => D u.w) (fun u => b u.w) := k.capture
  unfold HasAnswer Source.answer
  apply hd.tab
  apply Runs.pair
  · apply ((ha.mark hi).disj (hb.mark hi)).congr
    intro u
    simp [Cells.combine]
  · exact (ha.mark hi).branch (ha.addr hi) (hb.addr hi)

theorem HasInput.allJobs (h : HasInput e D) (p : ∀ x, (D x).Label → Prop)
    [∀ x, DecidablePred (p x)] (k : Runs (read (fun x => (D x).ids) e (fun x => (D x).job))
      (fun u => decide (p u.w u.item))) :
    Runs e (fun x => decide (∀ i, p x i)) := by
  apply (Scan.all h.ids (fun x i => decide (p x i)) k).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [(D x).all]

theorem HasAnswer.pairTest (h : HasAnswer e D a) (hi : HasJob e D i) (hj : HasJob e D j) :
    Runs e (fun x => decide (j x ∈ (a x).tasks → i x ≠ j x → (D x).X.Meet (i x) (j x) →
      (a x).addr (i x) + (D x).X.height (i x) ≤ (a x).addr (j x) ∨
      (a x).addr (j x) + (D x).X.height (j x) ≤ (a x).addr (i x))) := by
  have b := h.addr hi
  have c := h.addr hj
  exact (h.mark hj).imp ((hi.eq hj).compl.imp ((hi.meet hj).imp
    (((b.add hi.height).le c).disj ((c.add hj.height).le b))))

theorem HasAnswer.verify (h : HasAnswer e D a) (hd : HasInput e D) :
    Runs e (fun x => Board.verify (D x).X (a x)) := by
  let r := read (fun x => (D x).ids) e (fun x => (D x).job)
  let s := read (fun u : Cursor (fun x => (D x).ids) => (D u.w).ids) r (fun u => (D u.w).job)
  have hi : HasJob r (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have ha : HasAnswer r (fun u => D u.w) (fun u => a u.w) := h.capture
  have hs : HasInput r (fun u => D u.w) := hd.capture
  have hj : HasJob s (fun u => D u.w.w) (fun u => u.item) := HasJobs.item
  have ht : HasAnswer s (fun u => D u.w.w) (fun u => a u.w.w) := ha.capture
  have hv : HasJob s (fun u => D u.w.w) (fun u => u.w.item) := hi.capture
  have b := ha.addr hi
  unfold Board.verify
  apply Runs.conj
  · apply hd.allJobs
    exact (ha.mark hi).imp (((Runs.const 0).le b).conj ((b.add hi.height).le hs.capacity))
  · apply hd.allJobs
    apply (ha.mark hi).imp
    apply hs.allJobs
    exact ht.pairTest hv hj

end SAP.Runtime
