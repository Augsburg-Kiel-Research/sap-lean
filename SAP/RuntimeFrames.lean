/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeMoves

@[expose] public section

/-! # Compiling the graph planner input -/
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


theorem GameInput.menu (h : GameInput e P C) (hi : HasJob e (fun x => (P x).D) i)
    (hv : HasNode e P v) (hq : HasClocks e (fun x => (r x).val)) :
    Runs e (fun x => ((P x).book (C x)).menu
      (Graph.stage (C x) (P x).G (i x) (some (v x,r x)))) := by
  apply ((h.actions (r := r) hq hi hv).append h.stop.single).congr
  intro x
  simp only [Book.menu,Graph.stage,leaves_options,List.map_append,List.map_singleton]

omit [∀ x, DecidableEq (P x).σ] in
theorem GameInput.rows {A : Type} [Code A] (h : GameInput e P C)
    (a : ∀ x, Graph.State (C x) (P x).σ → A)
    (nil : Runs e (fun x => a x none))
    (step : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
      Runs r (fun x => e (p x)) →
      ∀ {v : ∀ x, (P (p x)).σ}
        {q : ∀ x, RecordState.State (C (p x)).n (m (p x)) (P (p x)).k},
      HasNode r (fun x => P (p x)) v →
      HasClocks r (fun x => (q x).val) →
      Runs r (fun x => a (p x) (some (v x,q x)))) :
    Runs e (fun x => (Graph.states (C x) (P x).G).map (a x)) := by
  let c := Runtime.read (fun x => (P x).G.vertices) e (fun x => (P x).key)
  let l := fun u : Cursor (fun x => (P x).G.vertices) =>
    RecordState.states (C u.w).n (m u.w) (P u.w).k
  let d := Runtime.read l c (fun u => Clocks.state (C u.w).n (m u.w) (P u.w).k)
  have hc : GameInput c (fun u => P u.w) (fun u => C u.w) := h.capture
  have hv : HasNode c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hn : HasNode d (fun u => P u.w.w) (fun u => u.w.item) := hv.capture
  have hq : HasClocks d (fun u => u.item.val) := Runs.item _ _ _
  apply Scan.cons _ nil
  apply Scan.bind h.arena.vertices
  apply Scan.mapTo hc.cfg.states
  exact step (fun u : Cursor l => u.w.w) (Runs.input d).fst.fst (q := fun u => u.item) hn hq

theorem GameInput.frame (h : GameInput e P C) (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => ((P x).book (C x)).frame (Graph.stage (C x) (P x).G (i x))) := by
  apply h.rows
  · exact (Runs.const []).pair h.stop.single
  · intro Γ T _ p r k v q hv hq
    have hr := h.base p k
    have hj : HasJob r (fun x => (P (p x)).D) (fun x => i (p x)) := hi.base (p := p) k
    exact (hv.pair hq).single.pair (hr.menu (r := q) hj hv hq)

theorem GameInput.available (h : GameInput e P C) :
    Available e (fun x => (P x).book (C x)) := by
  refine ⟨?_,?_,?_,h.cfg.data.coords h.cfg.cols,h.cfg.cost⟩
  · apply h.rows
    · exact Runs.const []
    · intro Γ T _ p r k v q hv hq
      exact (hv.pair hq).single
  · let r := Runtime.read (fun x => (C x).T.ids.reverse) e (fun x => (P x).D.job)
    have hr : GameInput r (fun u => P u.w) (fun u => C u.w) := h.capture
    have hi : HasJob r (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
    apply Scan.mapTo h.cfg.ids.rev
    exact hr.frame hi
  · unfold Book.start Book.line tabulate
    simp only [List.map_map]
    apply h.rows
    · exact (Runs.const []).pair h.cfg.value.neg
    · intro Γ T _ p r k v q hv hq
      exact (hv.pair hq).single.pair (.const 0)

end SAP.Runtime
