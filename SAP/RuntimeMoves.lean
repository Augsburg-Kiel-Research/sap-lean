/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeCards
public import SAP.RuntimeFiltered

@[expose] public section

/-! # The graph planner action list and vertex menus -/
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

def takes {S F : Type} (P : Arena S F) {m : ℕ} (C : Fixed.Config P.D.X m P.k)
    (s : Fin P.k → RecordState) (a : P.E) (i : P.D.Label) :=
  ((List.finRange P.k).filter (fun c => P.G.allowed a c && C.allowed i c)).map
    (Graph.take C P.G s a i)

theorem GameInput.takes (h : GameInput e P C) (hq : HasClocks e q)
    (ha : HasEdge e P a) (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => (takes (P x) (C x) (q x) (a x) (i x)).map ((P x).book (C x)).card) := by

  have hs : Runs e (fun x => ((List.finRange (P x).k).filter
      (fun c => (P x).G.allowed (a x) c && (C x).allowed (i x) c)).map fun c =>
        ((P x).book (C x)).card (Graph.take (C x) (P x).G (q x) (a x) (i x) c)) := by
    apply h.cfg.cols.choices
    · intro Γ T _ p r k c hc
      exact (h.base p k).allowed (c := c) (a := fun x => a (p x))
        (ha.base (p := p) k) (hi.base (p := p) k) hc
    · intro Γ T _ p r k c hc ok
      exact (h.base p k).take (c := c) (q := fun x => q (p x)) (a := fun x => a (p x))
        (hq.base (p := p) k) (ha.base (p := p) k) (hi.base (p := p) k) hc
        (fun x => (Bool.and_eq_true_iff.mp (ok x)).2)
  exact hs.congr fun x => (List.map_map
    (f := Graph.take (C x) (P x).G (q x) (a x) (i x))
    (g := ((P x).book (C x)).card)
    (l := (List.finRange (P x).k).filter
      (fun c => (P x).G.allowed (a x) c && (C x).allowed (i x) c))).symm

omit [∀ x, DecidableEq (P x).σ] in
theorem GameInput.edges (h : GameInput e P C) (hq : HasClocks e q)
    (hi : HasJob e (fun x => (P x).D) i) (hv : HasNode e P v) :
    HasEdges e P (fun x => ((P x).G.edges (i x) (v x)).filter ((P x).G.clear (q x))) := by
  let c := read (fun x => (P x).G.edges (i x) (v x)) e (fun x => (P x).edge)
  have hc : GameInput c (fun u => P u.w) (fun u => C u.w) := h.capture
  have ha : HasEdge c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.filter (h.arena.edges id (Runs.input _) (s := v) hi hv)
  have hq' : HasClocks c (fun u => q u.w) := hq.capture
  exact hc.clear hq' ha

theorem GameInput.actions (h : GameInput e P C)
    (hq : HasClocks e (fun x => (r x).val))
    (hi : HasJob e (fun x => (P x).D) i) (hv : HasNode e P v) :
    Runs e (fun x => (Graph.actions (C x) (P x).G (r x) (i x) (v x)).map
      ((P x).book (C x)).card) := by
  let l := fun x => ((P x).G.edges (i x) (v x)).filter ((P x).G.clear (r x).val)
  let c := read l e (fun x => (P x).edge)
  have hc : GameInput c (fun u => P u.w) (fun u => C u.w) := h.capture
  have ha : HasEdge c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht : HasClocks c (fun u => (r u.w).val) := hq.capture
  have hj : HasJob c (fun u => (P u.w).D) (fun u => i u.w) := hi.capture
  have edges := h.edges (q := fun x => (r x).val) hq hi hv
  apply Scan.bind edges
  apply Scan.cons
  · exact hc.takes ht ha hj
  · exact hc.skip (r := fun u => r u.w) ht ha

end SAP.Runtime
