/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostRun
public import SAP.CellsTimeExpiry

@[expose] public section

/-! Two independent witnesses can be represented by the next expiration of each required event. -/
namespace SAP.Runtime
open Cells


open Bundles Quantitative.Path.Slots
open scoped Low
set_option synthInstance.maxSize 512
variable {S F V : Type}

namespace ClockGraph
variable (P : ClockGraph S F V) (W : P.E → Fin 2 → Bool)

abbrev flagged : SlotGraph P.D.Label P.σ P.E P.m P.k 2 :=
  ⟨P.G.start,P.G.accepts,P.G.vertices,P.G.covered,P.G.edges,P.G.time,P.G.timestamp,P.G.dst,
    P.G.allow,P.G.offer,W,P.G.reward⟩

abbrev witness (B : Board P.D.X P.m P.k) : Observer S (List (Job × S) × List F) (List ℕ) where
  G := P.chart B
  ν := Expiry P.m 2
  obs := expiryCode P.m 2
  A := (P.flagged W).check B.T

end ClockGraph

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}
    {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {W : ∀ x, (P x).E → Fin 2 → Bool} {a : ∀ x, (P x).Arc}
    {j : ∀ x, Label (P x).D.Label (P x).m}
    {v : ∀ x, Expiry (P x).m 2}

structure HasFlags (e : Ω → R) (P : Ω → ClockGraph S F V)
    (W : ∀ x, (P x).E → Fin 2 → Bool) : Prop where
  info : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {a : ∀ x, (P (p x)).E}, Runs r (fun x => (P (p x)).edge (a x)) →
      HasColumns r (fun x => W (p x) (a x))

omit [Code S] [Code V] in
theorem HasFlags.base (h : HasFlags e P W) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasFlags r (fun x => P (p x)) (fun x => W (p x)) where
  info q _ hk a ha := h.info (p ∘ q) (k.base (p := q) hk) (a := a) ha

omit [Code V] in
theorem HasFlags.flags (h : HasFlags e P W) (ha : HasClockArc e P a) :
    HasColumns e (fun x => ((P x).flagged (W x)).flags (a x)) := by
  apply HasSum.byCases ha (fun x a => List.ofFn (((P x).flagged (W x)).flags a))
  · exact Runs.const [false,false]
  · let c := read (fun x => (a x).getRight?.toList) e (fun x => (P x).edge)
    exact h.info Cursor.w (Runs.input c).fst (a := fun u => u.item) (Runs.item _ _ _)

omit [Code V] in
theorem HasFlags.update (h : HasFlags e P W) (hb : HasBoard e (fun x => (P x).D) B)
    (hi : HasJob e (fun x => (P x).D.expanded (B x).T) j)
    (ha : HasClockArc e P a) (hv : HasExpiry e v) :
    HasExpiry e (fun x => ((P x).witness (W x) (B x)).A.back (j x) (a x) (v x)) := by
  let c := read (fun _ => List.finRange 2) e (fun _ i => i.val)
  have hc : Runs c (fun u => u.item.val) := Runs.item _ _ _
  have hx : HasExpiry c (fun u => v u.w) := hv.capture
  have ht : HasColumns c (fun u => ((P u.w).flagged (W u.w)).flags (a u.w)) :=
    (h.flags ha).capture
  have first := hb.expanded.first.apply hi
  have old := hx.apply (c := fun u => u.item) hc
  have use := ht.apply (i := fun u => u.item) hc
  have key := (first.capture.leN old).branch first.capture old
  suffices hh : HasColumns e (fun x i =>
      (((P x).witness (W x) (B x)).A.back (j x) (a x) (v x) i).val) from hh
  apply (Runs.const 2).columns
  apply (use.test.branch key old).congr
  intro u
  change _ = (Witness.update (SlotGraph.schedule (B u.w).T)
    ((P u.w).flagged (W u.w)).flags (j u.w) (a u.w) (v u.w) u.item).val
  simp only [Witness.update,Witness.start]
  split <;> rfl

end SAP.Runtime
