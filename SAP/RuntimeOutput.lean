/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeFrames

@[expose] public section

/-! # The encoded path and purchases of a complete graph play -/
namespace SAP.Runtime
open Cells


open Policy Planner
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R T S F : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Arena S F} {m : Ω → ℕ}
    {C : ∀ x, Fixed.Config (P x).D.X (m x) (P x).k}

variable {q : ∀ x, Fin (P x).k → RecordState} {a : ∀ x, (P x).E}
    {i : ∀ x, (P x).D.Label} {c : ∀ x, Fin (P x).k}


variable [∀ x, DecidableEq (P x).σ]


variable {r : ∀ x, RecordState.State (C x).n (m x) (P x).k}
    {v : ∀ x, (P x).σ}


variable [DecidableEq S]

theorem HasArena.play (h : HasArena e P) (cfg : HasConfig e (fun x => (P x).D) C) :
    Runs e (fun x => (P x).saved (Graph.play (C x) (P x).G).1) := by
  let g : GameInput e P C := ⟨h,cfg⟩
  let start := fun x => Graph.startState (C x) (P x).G
  have hs : Runs e (fun x => (P x).stateKey (C x) (start x)) :=
    (h.start.pair (HasClocks.empty cfg.cols)).single
  have ha := g.available
  let w := fun x => (([],[]) : Graph.W (P x).D.Label (P x).E (P x).k)
  have edges := ha.output (s := start) hs w (fun x w => w.1.map (P x).edge)
    Prod.fst (Runs.input _).fst (fun x => (P x).edges_emitted (C x)) (fun _ => rfl)
  have picks := ha.output (s := start) hs w (fun x w => (P x).D.picks (P x).k w.2)
    Prod.snd (Runs.input _).snd (fun x => (P x).picks_emitted (C x)) (fun _ => rfl)
  exact edges.pair picks

end SAP.Runtime
