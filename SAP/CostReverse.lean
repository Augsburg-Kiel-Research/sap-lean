/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostObserve

@[expose] public section

/-! Project the path of a solved diagram back to its original transitions. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → Observer S F V}

variable {i : ∀ x, (P x).G.D.Label} {s : ∀ x, (P x).joint.σ}
    {a : ∀ x, (P x).joint.E} {v : ∀ x, (P x).ν} {z : ∀ x, Option (P x).ν}

theorem HasMaybe.map {I J : Ω → Type} {A B : Type} [Code A] [Code B]
    {l : ∀ x, Option (I x)} {b : ∀ x, I x → A}
    (h : HasMaybe e b l) (f : ∀ x, I x → J x) (g : ∀ x, J x → B)
    (k : Runs (read (fun x => (l x).toList) e b) (fun u => g u.w (f u.w u.item))) :
    HasMaybe e g (fun x => (l x).map (f x)) :=
  (Scan.mapTo h f g k).congr fun x => by dsimp only; cases l x <;> rfl

omit [Code S] in
theorem HasObserver.project {z : ∀ x, (P x).joint.Output}
    (h : Runs e (fun x => (P x).joint.result (z x))) :
    Runs e (fun x => (P x).G.result (Reverse.result (z x))) := by
  have hr := h.fst.select (fun _ a => a.2.1) Runs.slot.snd.fst
  apply (hr.pair h.snd).congr
  intro x
  simp only [Chart.result,Reverse.result,Reverse.raw,List.map_map]
  rfl

theorem HasObserver.solve [DecidableEq S] [DecidableEq F] [DecidableEq V]
    [∀ x, DecidableEq (P x).G.E]
    {m : Ω → ℕ} {B : ∀ x, Board (P x).G.D.X (m x) (P x).G.k}
    (h : HasObserver e P) (hb : HasBoard e (fun x => (P x).G.D) B)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasMaybe e (fun x => (P x).G.result)
      (fun x => (P x).A.solve (P x).G.G (B x) (bounds x) η hp hu) := by
  have hm := HasChart.solve (P := fun x => (P x).joint) (B := B) h.joint hb bounds η hp hu
  let L := fun x => ((P x).joint.G.solve (B x) (bounds x) η hp hu).toList
  apply HasMaybe.map hm (fun _ => Reverse.result)
  exact HasObserver.project (P := fun u : Cursor L => P u.w) (z := fun u => u.item) (Runs.item _ _ _)

end SAP.Runtime
