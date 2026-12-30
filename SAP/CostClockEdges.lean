/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostClock

@[expose] public section

/-! Job transitions keep the vertex unchanged. Slot transitions read a row of the graph. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

theorem HasClockGraph.arcs (h : HasClockGraph e P) (hb : HasBoard e (fun x => (P x).D) B)
    (hj : HasJob e (fun x => (P x).D.expanded (B x).T) j)
    (hs : Runs e (fun x => (P x).key (s x))) :
    Scan e (fun x => (P x).G.diagram.edges (j x) (s x)) (fun x => (P x).arc) := by
  let f := fun x (a : (P x).D.Label ⊕ Fin (P x).m) =>
    (Sum.elim (fun i => [Sum.inl (i,s x)]) (fun t =>
      ((P x).G.edges t (s x)).map Sum.inr) a).map (P x).arc
  apply (hb.timeslots.who hj).byCases f
  · exact ((((Runs.item _ _ _).pair hs.capture).single.pair (Runs.const [])).single)
  · let L := fun x => (ofLex (j x)).getRight?.toList
    let d := read L e (fun x => tickKey (P x).m)
    have hc : HasClockGraph d (fun u => P u.w) := h.capture
    have he := hc.edges id (Runs.input d) (t := fun u => u.item) (s := fun u => s u.w)
      (Runs.item _ _ _) hs.capture
    apply Scan.mapTo he (fun _ => Sum.inr)
    exact (Runs.const []).pair (Runs.item _ _ _).single

end SAP.Runtime
