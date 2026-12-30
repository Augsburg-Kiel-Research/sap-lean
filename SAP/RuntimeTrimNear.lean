/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimDiary
public import SAP.RuntimeTrimOptions
public import SAP.RuntimeIteration

@[expose] public section

/-! # Memoized near-origin search for each fixed history width -/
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


theorem HasBook.logTable (h : HasBook e P) (hg : Runs e grid) (k : ℕ) (hr : Runs e roof)
    (hb : HasMark e P b) {t : Ω → ℕ} (ht : Runs e t) :
    HasDiary e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).table (t x)) := by
  let c := fun x j =>
    (((P x).logbook (grid x) k (roof x) (b x)).table j).map (P x).entry
  refine Runs.iter ht c (.const []) ?_ (h.diarySize hg k roof b)
    (fun x j _ => (P x).diary_size _ _ _ _ j)
  exact (h.pull Lap.w (Runs.input (iterInput e t c)).fst.fst).historyStep
    hg.outer k hr.outer hb.outer (idx := Lap.i) Runs.prev

theorem HasBook.historySolve (h : HasBook e P) (hg : Runs e grid) (k : ℕ) (hr : Runs e roof)
    (ha : HasMark e P a) (hb : HasMark e P b) :
    HasPieces e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).solve (a x)) := by
  have ht := h.logTable hg k hr hb (h.data.card.plus (.const 1))
  have hm : HasMoment e P (fun x => ⟨0,a x,∅⟩) :=
    (Runs.const 0).pair (ha.pair (HasSet.empty (a := fun x => (P x).D.key)))
  apply Scan.mapTo (HasDiary.find ht hm)
  exact HasDiary.item

theorem HasBook.near (h : HasBook e P) (hv : Rationals e V) (k : ℕ) (hr : Runs e roof)
    (ha : HasMark e P a) (hb : HasMark e P b) :
    HasPieces e P (fun x => (Trim.near (P x).survey (P x).D.X (P x).test
      (V x) k (roof x) (b x)).solve (a x)) :=
  h.historySolve (h.points hv).sorted k hr ha hb

end Low
end SAP.Runtime
