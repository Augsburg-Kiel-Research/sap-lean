/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostChart

@[expose] public section

/-! Viability of each diagram vertex, computed from the terminal layer backwards. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Chart S F}

variable {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {v : ∀ x, List (P x).σ}

theorem HasChart.finalLayer (h : HasChart e P) :
    Scan e (fun x => (P x).G.live []) (fun x => (P x).key) := by
  let L := fun x => (P x).G.vertices
  let d := read L e (fun x => (P x).key)
  have hs : HasSite d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.filter h.vertices (fun x => (P x).G.accepts)
  exact h.accept Cursor.w (r := d) (Runs.input _).fst hs

variable [DecidableEq S]

theorem HasChart.endTest (h : HasChart e P)
    (hv : Scan e v (fun x => (P x).key)) :
    Runs (read (fun x => (P x).G.edges (i x) (s x)) e (fun x => (P x).edge))
      (fun u => decide ((P u.w).G.dst u.item ∈ v u.w)) := by
  let L := fun x => (P x).G.edges (i x) (s x)
  let d := read L e (fun x => (P x).edge)
  have hc : HasArcKey d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht := (h.info Cursor.w (r := d) (Runs.input _).fst (a := fun u => u.item) hc).1
  have hw : Scan d (fun u => v u.w) (fun u => (P u.w).key) := hv.capture
  exact Scan.mem hw (fun u => (P u.w).key.injective) ht

theorem HasChart.reach (h : HasChart e P)
    (hv : Scan e v (fun x => (P x).key))
    (hi : HasJob e (fun x => (P x).D) i) (hs : HasSite e P s) :
    Runs e (fun x => ((P x).G.edges (i x) (s x)).any fun a =>
      decide ((P x).G.dst a ∈ v x)) :=
  Scan.any (h.edges id (Runs.input e) hi hs) _ (h.endTest (i := i) (s := s) hv)

theorem HasChart.nextLayer (h : HasChart e P)
    (hv : Scan e (fun x => (P x).G.live (l x)) (fun x => (P x).key))
    (hi : HasJob e (fun x => (P x).D) i) :
    Scan e (fun x => (P x).G.live (i x :: l x)) (fun x => (P x).key) := by
  let d := read (fun x => (P x).G.vertices) e (fun x => (P x).key)
  have hh : HasChart d (fun u => P u.w) := h.capture
  have hs : HasSite d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hj : HasJob d (fun u => (P u.w).D) (fun u => i u.w) := hi.capture
  have hk : Scan d (fun u => (P u.w).G.live (l u.w)) (fun u => (P u.w).key) := hv.capture
  apply Scan.filter h.vertices (fun x t => ((P x).G.edges (i x) t).any fun a =>
    decide ((P x).G.dst a ∈ (P x).G.live (l x)))
  exact hh.reach hk hj hs

end SAP.Runtime
