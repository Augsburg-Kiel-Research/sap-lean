/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeClear
public import SAP.QuantitativeTimeTapeCourse

@[expose] public section

/-! Fixed-address requests and the associated permitted tape. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

variable {u : ∀ x, Answer (D x).Label}

theorem fixedTape (hd : HasInput e D) (hs : Jobs e D s)
    (hu : HasAnswer e D u) (ht : HasState e D t) :
    HasTape e D (fun x => Time.fixed (D x).X (s x) (u x) (t x)) := by
  have hw : Tiles e D (fun x => Time.permitted (D x).X (s x) (u x)) := by
    refine Scan.filter (timeEdges hd hs) _ ?_
    exact Tiles.item.supports hd.capture (u := fun v : Cursor (fun x => Time.edges (D x).X (s x)) => u v.w) hu.capture
  exact makeTape hd false hw ht (a := fun _ => none) (.const [])
    (f := fun _ _ => 0) (by intros; exact .const 0)

theorem oneRequest (hd : HasInput e D) {j : ∀ x, (D x).Label} (hj : HasJob e D j)
    (hl : Runs e l) : HasAnswer e D (fun x => ⟨{j x},fun _ => l x⟩) :=
  answer hd (HasSet.insert HasSet.empty (i := j) hj) (hd.tab _ hl.capture)

theorem requests (hd : HasInput e D) (hs : Jobs e D s) :
    HasAnswers e D (fun x => Time.requests (D x).X (s x)) := by
  unfold Time.requests
  refine Scan.cons (Scan.bind hs.sorted _ _ ?_) hd.skip
  let c := read (fun x => (s x).sort (· ≤ ·)) e (fun x => (D x).job)
  have hc : HasInput c (fun u => D u.w) := hd.capture
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  apply Scan.mapTo (timePoints hc).records
  exact oneRequest hc.capture (j := fun v => v.w.item) hi.capture Runs.slot

end Low

end SAP.Runtime
