/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostTotal

@[expose] public section

/-! Solving a diagram, including the case of an unreachable terminal state. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Chart S F}

variable {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {v : ∀ x, List (P x).σ}

variable {m : Ω → ℕ} {B : ∀ x, Board (P x).D.X (m x) (P x).k}

omit [Code S] in
theorem HasChart.project {z : ∀ x, ((P x).net (B x).T).Output}
    (h : HasSolution e (fun x => (P x).net (B x).T) z) :
    Runs e (fun x => (P x).result (Diagram.result (z x))) := by
  have hh : Scan e (fun x => (z x).route) (fun x => singletonKey (P x).edge) := h.fst
  have hr : Scan e (fun x => (z x).route.filterMap id) (fun x => (P x).edge) :=
    Scan.options hh (fun _ => id) (Runs.item _ _ _)
  exact hr.pair h.snd

theorem HasChart.solve [DecidableEq S] [DecidableEq F] [∀ x, DecidableEq (P x).E]
    (h : HasChart e P) (hb : HasBoard e (fun x => (P x).D) B)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasMaybe e (fun x => (P x).result) (fun x => (P x).G.solve (B x) (bounds x) η hp hu) := by
  have hn := h.net (fun x => (B x).T) hb.cols hb.ids
  have hv := h.live hb.ids.rev
  have hg := Scan.mem hv (fun x => (P x).key.injective) h.start
  have hm := hn.solve (B := B) hb bounds η hp hu
  have ha := HasChart.project (P := P) (B := B) hm
  apply (hg.branch ha.single (.const [])).congr
  intro x
  simp only [Diagram.solve,Chart.net]
  split <;> rfl

end SAP.Runtime
