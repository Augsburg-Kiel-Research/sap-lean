/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeLabel
public import SAP.OuterProgram

@[expose] public section

/-! # Deterministic polynomial time for both outer dissection algorithms -/
namespace SAP.Runtime
open Quantitative.Cutoff Turing.MultiTapeTM

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (D x).Label}


theorem HasJobs.outerTable (h : HasJobs e D l) (hd : HasInput e D) (k W K : ℕ) (far : Bool) :
    HasAnswer e D (fun x => outerTable (D x).X k (l x) W K (D x).tag far) := by
  let g := outerLimits W K
  let g' := {g with depth := g.depth+1}
  have hl := h.places hd k g'
  exact HasPlaces.outerSolve hl hd (fun _ _ hp => Contact.Drawing.starts hp)
    far g.windows ((W+2)^8) g.degree (outerWidth k g)

theorem HasJobs.outerOutputs (h : HasJobs e D l) (hd : HasInput e D) (k W K : ℕ) :
    HasAnswers e D (fun x => outerOutputs (D x).X k (l x) W K (D x).tag) :=
  (h.outerTable hd k W K false).cons (h.outerTable hd k W K true).single

theorem outer_time (k W K : ℕ) (far : Bool) :
    ∃ f : Input → Output, ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data = D.answer (outerTable D.X k D.ids W K D.tag far) :=
  HasJobs.outerTable (HasInput.ids (Runs.input Source.data)) (Runs.input Source.data) k W K far

end SAP.Runtime
