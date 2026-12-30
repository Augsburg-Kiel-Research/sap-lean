/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostChains

@[expose] public section

/-! A private chain state stores the suffix that remains to be traversed. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots

namespace ClockGraph
variable (P : ClockGraph S F V) {n : ℕ} (keep : P.E → Bool)
    (rows : Fin n → Chains.Row P.σ P.E)

def stepsKey : List P.E ↪ List F :=
  ⟨List.map P.edge,List.map_injective_iff.mpr P.edge.injective⟩

def tailKey : {l : List P.E // l ∈ Chains.pool rows} ↪ List F where
  toFun l := P.stepsKey l.val
  inj' := fun _ _ h => Subtype.ext (P.stepsKey.injective h)

abbrev state := disjKey P.key (P.tailKey rows)
abbrev ticket (n : ℕ) := P.edge.prodMap (P.stepsKey.prodMap (singletonKey (tickKey n)))

abbrev chain : ClockGraph (List S × List (List F)) (F × List F × List ℕ) V where
  D := P.D
  m := P.m
  k := P.k
  σ := Chains.State rows
  E := Chains.Ticket P.E n
  ν := P.ν
  key := P.state rows
  edge := P.ticket n
  obs := P.obs
  G := Chains.graph P.G keep rows
  A := P.A.ticket n

end ClockGraph

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

variable {n : Ω → ℕ} {rows : ∀ x, Fin (n x) → Chains.Row (P x).σ (P x).E}
    {keep : ∀ x, (P x).E → Bool} {ts : ∀ x, List (Fin (P x).m)}

theorem HasChains.count (h : HasChains e P keep rows) : Runs e n :=
  h.lines.count.congr fun _ => List.length_ofFn

theorem HasChains.line (h : HasChains e P keep rows)
    {j : ∀ x, Fin (n x)} (hj : Runs e (fun x => (j x).val)) :
    Runs e (fun x => (P x).line (rows x (j x))) := by
  have hd := h.clock.start.pair (Runs.const (([],0) : List F × ℚ))
  exact ((h.lines.atIndex hj).getD hd).congr fun _ => by simp

end SAP.Runtime
