/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostCandidate

@[expose] public section

/-! The complete network optimizer, including all profit guesses, in polynomial time. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

variable {m : Ω → ℕ} {B : ∀ x, Board (P x).D.X (m x) (P x).k}
    {C : ∀ x, Fixed.Config (P x).D.X (m x) (P x).k}
    {w : ∀ x, (P x).Path}

variable [DecidableEq S] [DecidableEq F] [∀ x, DecidableEq (P x).E]

theorem HasNet.trials (h : HasNet e P) (hb : HasBoard e (fun x => (P x).D) B)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    Scan e (fun x => (P x).N.trials (B x) (bounds x) η hp hu) (fun x => (P x).output) := by
  let cfg := fun x => (B x).config (bounds x) η hp hu
  let d := read (fun x => (B x).T.ids) e (fun x => (P x).D.job)
  have hc : HasConfig e (fun x => (P x).D) cfg := hb.config bounds η hp hu
  have ht : HasConfig d (fun u => (P u.w).D) (fun u => cfg u.w) := hc.capture
  have hh : HasNet d (fun u => P u.w) := h.capture
  have hg : HasBoard d (fun u => (P u.w).D) (fun u => B u.w) := hb.capture
  have hi : HasJob d (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
  let run := fun x i => (P x).N.candidate (B x) ((cfg x).guess i)
  let guess := fun u : Cursor (fun x => (B x).T.ids) => (cfg u.w).guess u.item
  have hc' : HasConfig d (fun u => (P u.w).D) guess := ht.guess hi
  have hv := hh.candidate (C := guess) (m := fun u => m u.w)
    (fun u => B u.w) hg (fun u => bounds u.w) hc' (fun _ => rfl) (fun _ => rfl)
  have trials : Scan e (fun x => (B x).T.ids.map (run x)) (fun x => (P x).output) := by
    exact Scan.mapTo hb.ids run (fun x => (P x).output) hv
  exact Scan.cons trials (i := fun x => (P x).N.fallback (B x)) (h.fallback B hb.ids)

theorem HasNet.solve (h : HasNet e P) (hb : HasBoard e (fun x => (P x).D) B)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasSolution e P (fun x => (P x).N.solve (B x) (bounds x) η hp hu) := by
  let L := fun x => (P x).N.trials (B x) (bounds x) η hp hu
  let d := read L e (fun x => (P x).output)
  have hh : HasNet d (fun u => P u.w) := h.capture
  have hv : HasSolution d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.argmax (h.trials hb bounds η hp hu) (fun x => (P x).N.score (P x).D.X)
    (hv.reward hh)
  intro x
  unfold Network.solve
  cases he : ((P x).N.trials (B x) (bounds x) η hp hu).argmax ((P x).N.score (P x).D.X) with
  | none => simp [Network.trials] at he
  | some => rfl

end SAP.Runtime
