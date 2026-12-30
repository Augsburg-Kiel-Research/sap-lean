/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeRecover
public import SAP.RuntimeJoint
public import SAP.RuntimeOutput

@[expose] public section

/-! The complete first comparison, including guesses, placement, verification and the explicit fallback. -/
namespace SAP.Runtime
open Cells



variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → Sheet}
    {C : ∀ x, Fixed.Config (P x).D.X (P x).m (P x).k}
    {l : ∀ x, List (P x).B.Arc}
    {w : ∀ x, Graph.W (P x).D.Label (P x).B.Arc (P x).k}

theorem HasSlots.candidate (h : HasSlots e P)
    (hp : ∀ x, (P x).B.Bounds) (hc : HasConfig e (fun x => (P x).D) C)
    (ht : ∀ x, (C x).T = (P x).B.T) (hw : ∀ x, (C x).width = (P x).B.width) :
    HasAnswer e (fun x => (P x).D) (fun x => (P x).B.candidate (C x)) := by
  have hwit := h.arena.play (C := C) hc
  exact h.recover (w := fun x => (Graph.play (C x) (P x).B.graph).1)
    hp hc ht hw hwit.fst hwit.snd

theorem HasSlots.outputs (h : HasSlots e P) (K : ℕ) (hk : ∀ x, (P x).k = K)
    (bounds : ∀ x, (P x).B.Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasAnswers e (fun x => (P x).D) (fun x => (P x).B.outputs (bounds x) η hp hu) := by
  let cfg := fun x => (P x).B.config (bounds x) η hp hu
  let r := Runtime.read (fun x => (P x).B.T.ids) e (fun x => (P x).D.job)
  have hc : HasConfig e (fun x => (P x).D) cfg := h.config K hk bounds η hp hu
  have hs : HasSlots r (fun u => P u.w) := h.capture
  have ht : HasConfig r (fun u => (P u.w).D) (fun u => cfg u.w) := hc.capture
  have hi : HasJob r (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
  let attempts := fun x => (P x).B.T.ids.map fun i => (P x).B.candidate ((cfg x).guess i)
  have ha : HasAnswers e (fun x => (P x).D) attempts := by
    apply Scan.mapTo h.ids
    exact hs.candidate (fun u => bounds u.w) (ht.guess hi) (fun _ => rfl) (fun _ => rfl)
  let s := Runtime.read attempts e (fun x => (P x).D.answer)
  have hb : HasAnswer s (fun u => (P u.w).D) (fun u => u.item) := Runs.item _ _ _
  exact h.base.cons (Scan.filter ha (fun x => Board.verify (P x).D.X) (hb.verify hc.data.capture))

open Quantitative.Cutoff Slit
variable {D : Ω → Source}

theorem HasInput.firstOutputs (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Quantitative.Cutoff.firstOutputs
      (D x).X k (D x).ids (D x).nodup (D x).all) :=
  (h.firstSlots k).outputs (columns 1 (Quantitative.Cutoff.D k) (slit k) (band k))
    (fun x => (counts (D x).X k).2)
    (fun x => board_bounds (D x).X k (D x).ids (D x).nodup (D x).all)
    η (by norm_num [η,Quantitative.Cutoff.e,n]) (by norm_num [η,Quantitative.Cutoff.e,n])

theorem first_time (k : ℕ) :
    ∃ f : Input → List Output, Turing.MultiTapeTM.ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data =
        (Quantitative.Cutoff.firstOutputs D.X k D.ids D.nodup D.all).map D.answer :=
  HasInput.firstOutputs (Runs.input Source.data) k

end SAP.Runtime
