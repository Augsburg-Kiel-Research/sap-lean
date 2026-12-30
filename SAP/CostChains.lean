/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostArrive
public import SAP.CellsArrivalChains

@[expose] public section

/-! Encoding the credited paths from the preceding levels of a dissection. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots

namespace ClockGraph
variable (P : ClockGraph S F V)

def line (b : Chains.Row P.σ P.E) := (P.key b.enter,b.steps.map P.edge,b.credit)

def pick (n : ℕ) (b : Chains.Result P.D.Label P.E P.k n) :=
  (P.result b.toSolution,b.rows.map Fin.val)

end ClockGraph

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

variable {n : Ω → ℕ} {rows : ∀ x, Fin (n x) → Chains.Row (P x).σ (P x).E}
    {keep : ∀ x, (P x).E → Bool} {ts : ∀ x, List (Fin (P x).m)}

structure HasChains (e : Ω → R) (P : Ω → ClockGraph S F V) {n : Ω → ℕ}
    (keep : ∀ x, (P x).E → Bool)
    (rows : ∀ x, Fin (n x) → Chains.Row (P x).σ (P x).E) : Prop where
  clock : HasClockGraph e P
  lines : HasColumns e (fun x i => (P x).line (rows x i))
  keepEdge : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {a : ∀ x, (P (p x)).E}, Runs r (fun x => (P (p x)).edge (a x)) →
      Runs r (fun x => keep (p x) (a x))

theorem HasChains.base (h : HasChains e P keep rows) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) :
    HasChains r (fun x => P (p x)) (fun x => keep (p x)) (fun x => rows (p x)) where
  clock := h.clock.base p k
  lines := h.lines.base (p := p) k
  keepEdge q _ hk a ha := h.keepEdge (p ∘ q) (k.base (p := q) hk) (a := a) ha

theorem HasChains.capture (h : HasChains e P keep rows) {A : Type} [Code A]
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    HasChains (read l e a) (fun u => P u.w) (fun u => keep u.w) (fun u => rows u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
