/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostChains

@[expose] public section

/-! Restrict the sweep to the slots of a subproblem, padding the other slots with zero-cost transitions. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots

namespace ClockGraph
variable (P : ClockGraph S F V) (B : Board P.D.X P.m P.k) (ts : List (Fin P.m))

abbrev pad := (tickKey P.m).prodMap P.key
abbrev padded := disjKey P.pad P.edge

abbrev window : ClockGraph S (List (ℕ × S) × List F) (List V) where
  D := P.D
  m := P.m
  k := P.k
  σ := P.σ
  E := Window.Arc P.σ P.E P.m
  ν := Option P.ν
  key := P.key
  edge := P.padded
  obs := singletonKey P.obs
  G := Window.graph B.T P.G ts
  A := P.A.window

end ClockGraph

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

variable {ts : ∀ x, List (Fin (P x).m)} {t : ∀ x, Fin (P x).m}
    {v : ∀ x, Option (P x).ν}
    {w : ∀ x, Window.Arc (P x).σ (P x).E (P x).m}

abbrev HasDates (e : Ω → R) {m : Ω → ℕ} (ts : ∀ x, List (Fin (m x))) :=
  Scan e ts (fun _ t => t.val)

omit [Code S] [Code F] [Code V] in
theorem HasBoard.inside (hb : HasBoard e (fun x => (P x).D) B) (ht : HasDates e ts)
    (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => decide (Window.Inside (B x).T (ts x) (i x))) := by
  let d := read (fun x => List.finRange (P x).m) e (fun _ t => t.val)
  have hc : HasDates d (fun u => ts u.w) := ht.capture
  have hn : Runs d (fun u => u.item.val) := Runs.item _ _ _
  have hx := Scan.mem hc (fun _ => Fin.val_injective) (i := fun u => u.item) hn
  apply hb.times.forallFin (fun x t => Quantitative.Path.Sweep.Here (B x).T (i x) t.val → t ∈ ts x)
  exact ((((hb.first.apply hi).capture.leN hn).conj (hn.leN (hb.last.apply hi).capture))).imp hx

theorem HasClockGraph.windowEdges (h : HasClockGraph e P) (ht : HasDates e ts)
    (hn : Runs e (fun x => (t x).val)) (hs : Runs e (fun x => (P x).key (s x))) :
    Scan e (fun x => (Window.graph (B x).T (P x).G (ts x)).edges (t x) (s x))
      (fun x => (P x).padded) := by
  have hv := Scan.mem ht (fun _ => Fin.val_injective) (i := t) hn
  have he := h.edges id (Runs.input e) (t := t) (s := s) hn hs
  have hr := Scan.mapTo he (fun _ a => Sum.inr a) (fun x => (P x).padded)
    ((Runs.const []).pair (Runs.item _ _ _).single)
  apply (hv.branch hr (((hn.pair hs).single.pair (.const [])).single)).congr
  intro x
  by_cases hh : t x ∈ ts x <;> simp [Window.graph,hh]
  rfl

end SAP.Runtime
