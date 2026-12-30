/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimMove

@[expose] public section

/-! # Enumerating next actions in a bounded history -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}

variable {k : ℕ} {grid : Ω → List ℚ} {m : ∀ x, (P x).Moment}
    {ys : ∀ x, (P x).Diary} {c : ∀ x, (P x).σ}


theorem HasBook.moreMarks (h : HasBook e P) (k : ℕ) (hr : Runs e roof)
    (hm : HasMoment e P m) (hi : HasJob e (fun x => (P x).D) i) (hl : Runs e l)
    (hy : HasDiary e P ys) (grid : Ω → List ℚ) (b : ∀ x, (P x).σ) :
    HasPieces e P (fun x => (P x).survey.states.flatMap fun a =>
      (P x).survey.states.flatMap fun c => ((P x).logbook (grid x) k (roof x) (b x)).move
        (m x) (i x) (l x) a c (ys x)) := by
  let d := read (fun x => (P x).survey.states) e (fun x => (P x).key)
  have hc : HasBook d (fun u => P u.w) := h.capture
  have ha : HasMark d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply h.states.bind
  apply hc.states.bind
  exact hc.capture.move k hr.capture.capture hm.capture.capture hi.capture.capture
    hl.capture.capture ha.capture (Runs.item _ _ _) hy.capture.capture
    (fun u => grid u.w.w) (fun u => b u.w.w)

theorem HasBook.more (h : HasBook e P) (hg : Runs e grid) (k : ℕ) (hr : Runs e roof)
    (hm : HasMoment e P m) (hy : HasDiary e P ys) (b : ∀ x, (P x).σ) :
    HasPieces e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).more (m x) (ys x)) := by
  let d := read (fun x => (Finset.univ : Finset (P x).D.Label).sort (· ≤ ·))
    e (fun x => (P x).D.job)
  have hc : HasBook d (fun u => P u.w) := h.capture
  have hi : HasJob d (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
  have hv : Runs d (fun u => grid u.w) := hg.capture
  apply Scan.bind (allJobs h.data).sorted
  apply hv.records.bind
  exact hc.capture.moreMarks k hr.capture.capture hm.capture.capture hi.capture
    Runs.slot hy.capture.capture (fun u => grid u.w.w) (fun u => b u.w.w)

theorem HasBook.historyOptions (h : HasBook e P) (hg : Runs e grid) (k : ℕ) (hr : Runs e roof)
    (hb : HasMark e P b) (hm : HasMoment e P m) (hy : HasDiary e P ys) :
    HasPieces e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).options (m x) (ys x)) :=
  Scan.append (h.blank hm.atY hr hm.mark hb) (h.more hg k hr hm hy b)

private theorem flat_results {I J : Type} (l : List I) (f : I → Option J) :
    (l.flatMap fun i => (f i).toList.map (i,·)) = l.filterMap (fun i => (f i).map (i,·)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    cases f i <;> rfl

theorem HasBook.historyStep (h : HasBook e P) (hg : Runs e grid) (k : ℕ) (hr : Runs e roof)
    (hb : HasMark e P b) {idx : Ω → ℕ}
    (hy : HasDiary e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).table (idx x))) :
    HasDiary e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).table (idx x+1)) := by
  let d := read (fun x => ((P x).logbook (grid x) k (roof x) (b x)).keys)
    e (fun x => (P x).moment)
  have hc : HasBook d (fun u => P u.w) := h.capture
  have hm : HasMoment d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hx := hc.historyOptions hg.capture k hr.capture hb.capture hm hy.capture
  have ht := hc.argmax hx
  simp only [History.table,← flat_results]
  apply (h.moments hg k roof b).bind
  apply Scan.mapTo ht
  exact hm.capture.pair HasPieces.item

end Low
end SAP.Runtime
