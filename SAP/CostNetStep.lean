/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostNetTime

@[expose] public section

/-! Extend every outgoing edge by its best continuation and select the
first maximum. Thus the machine matches the tie rule of the network. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}
variable [DecidableEq S] {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {p : ∀ x, List (P x).E}
    {r : ∀ x, Network.Row (P x).σ (P x).E}

theorem HasNet.extensions (h : HasNet e P) (k : HasNetRow e P r)
    (hi : HasJob e (fun x => (P x).D) i) (hs : HasNetVertex e P s) :
    Scan e (fun x => ((P x).N.edges (i x) (s x)).map fun a =>
      a :: Network.read (r x) ((P x).N.dst a)) (fun x => (P x).route) := by
  let L := fun x => (P x).N.edges (i x) (s x)
  let d := read L e (fun x => (P x).edge)
  have he : HasRoute e P L := h.edges id (Runs.input e) hi hs
  have ha : HasStep d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht := (h.info Cursor.w (r := d) (Runs.input _).fst (a := fun u : Cursor L => u.item) ha).1
  have hr : HasNetRow d (fun u => P u.w) (fun u => r u.w) := k.capture
  apply Scan.mapTo he
  exact ha.cons (hr.lookup ht)

theorem HasNet.one (h : HasNet e P) (k : HasNetRow e P (fun x => (P x).N.table (l x)))
    (hi : HasJob e (fun x => (P x).D) i) (hs : HasNetVertex e P s) :
    HasRoute e P (fun x => (P x).N.best (i x :: l x) (s x)) := by
  let L := fun x => ((P x).N.edges (i x) (s x)).map fun a =>
    a :: (P x).N.best (l x) ((P x).N.dst a)
  let d := read L e (fun x => (P x).route)
  have hh : HasNet d (fun u => P u.w) := h.capture
  have hc : HasRoute d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  exact Scan.argmax (h.extensions k hi hs) (fun x => (P x).N.rewardOf) (hh.reward hc)
    _ (fun x => (P x).N.best_mem _ _ _)

end SAP.Runtime
