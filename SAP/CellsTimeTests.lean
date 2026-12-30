/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionAdvance
public import SAP.CellsTimePlans
public import SAP.CellsTimeSecond
public import SAP.CellsPositionScores

@[expose] public section

/-! Polynomial bit time for every away and extra position comparison. -/
namespace SAP.Runtime
open Cells


open Position

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Tiny.Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}
    {V : Ω → Plan} {p : Ω → Place} {U : Ω → Span}

open Quantitative.Cutoff

theorem HasSchedule.positionRun (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hv : HasPlan e V) (ht : HasEntries e D H)
    (ok : ∀ x, 2*r x < (D x).X.capacity) :
    HasAnswer e D (fun x => Layer.run (T x) (r x) (ok x) (a x) (V x) (H x)) :=
  h.finish (h.positionPositive hr ha hv ht ok)

theorem HasInput.positionList (h : HasInput e D) (k : ℕ) {I : Type} (L : List I)
    (f : Ω → I → Plan) (hv : ∀ i ∈ L, HasPlan e (fun x => f x i)) :
    HasAnswers e D (fun x => positionOutputs (D x).X k (D x).ids (D x).nodup
      (D x).all (L.map (f x))) := by
  induction L with
  | nil => exact Runs.const []
  | cons i L ih =>
    have hp := hv i List.mem_cons_self
    have hh := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
    let c := read (fun _ => List.range n) e (fun _ i => i)
    have hc : HasInput c (fun u => D u.w) := h.capture
    simp only [positionOutputs,List.map_cons,List.flatMap_cons] at hh ⊢
    apply Scan.append _ hh
    apply Scan.mapTo (Runs.const (List.range n)).records
    exact hc.schedule.positionRun (hc.radius k) Runs.slot hp.capture (hc.schedule.seedEntries k)
      (fun u => radius_small (D u.w).X k)

theorem HasInput.tests (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Quantitative.Cutoff.tests
      (D x).X k (D x).ids (D x).nodup (D x).all) := by
  have ha := h.positionList k ([false,true] ×ˢ List.finRange 4004)
    (fun x p => awayPlan (D x).X (D x).ids p.1 p.2)
    (fun p _ => h.plan p.1 4000 4004 p.2.val (by decide) (by decide))
  have hb := h.positionList k ([false,true] ×ˢ [false,true])
    (fun x p => extraPlan (D x).X (D x).ids p.1 p.2)
    (fun p _ => h.plan p.1 6432 6440 (((if p.2 then 3220 else 0)+6432:ℤ)%6440)
      (by decide) (by decide))
  simp only [Quantitative.Cutoff.tests,plans,positionOutputs,List.flatMap_append]
  exact Scan.append ha hb

theorem tests_time (k : ℕ) :
    ∃ f : Input → List Output, Turing.MultiTapeTM.ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data =
        (Quantitative.Cutoff.tests D.X k D.ids D.nodup D.all).map D.answer :=
  HasInput.tests (Runs.input Source.data) k

end SAP.Runtime
