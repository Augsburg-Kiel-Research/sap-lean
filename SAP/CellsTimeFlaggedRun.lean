/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeWitness

@[expose] public section

/-! Two lifetime tests on interleavings of credited paths with explicit controller choices. -/
namespace SAP.Runtime
open Cells


open Bundles Quantitative.Path.Slots
open scoped Low
set_option synthInstance.maxSize 512
variable {S F V : Type}

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}
    {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {W : ∀ x, (P x).E → Fin 2 → Bool} {a : ∀ x, (P x).Arc}
    {j : ∀ x, Label (P x).D.Label (P x).m}
    {v : ∀ x, Expiry (P x).m 2}

variable {n : Ω → ℕ} {rows : ∀ x, Fin (n x) → Chains.Row (P x).σ (P x).E}
    {keep : ∀ x, (P x).E → Bool} {ts : ∀ x, List (Fin (P x).m)}

omit [Code V] in
theorem HasFlags.window (h : HasFlags e P W) :
    HasFlags e (fun x => (P x).window (B x) (ts x))
      (fun x a j => Sum.elim (fun _ => false) (fun u => W x u j) a) := by
  constructor
  intro Γ T _ p r q a ha
  have he : HasSum r (fun x => (P (p x)).pad) (fun x => (P (p x)).edge) a := ha
  apply HasSum.byCases he (fun x a =>
    List.ofFn (fun j => Sum.elim (fun _ => false) (fun u => W (p x) u j) a))
  · exact Runs.const [false,false]
  · let c := read (fun x => (a x).getRight?.toList) r (fun x => (P (p x)).edge)
    exact (h.base p q).info Cursor.w (Runs.input c).fst (a := fun u => u.item) (Runs.item _ _ _)

omit [Code V] [Code S] in
theorem HasFlags.chain (h : HasFlags e P W) :
    HasFlags e (fun x => (P x).chain (keep x) (rows x))
      (fun x a => W x a.1) where
  info p _ q a ha := h.info p q (a := fun x => (a x).1) ha.fst

theorem HasFlags.run [DecidableEq S] [DecidableEq F] [DecidableEq V]
    (hw : HasFlags e P W) (h : HasChains e P keep rows)
    (hb : HasBoard e (fun x => (P x).D) B) (ht : HasDates e ts)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasMaybe e (fun x => (P x).pick (n x))
      (fun x => Chains.solve ((P x).flagged (W x)) (keep x) (rows x) (B x)
        (ts x) (bounds x) η hp hu) := by
  let Q := fun x => (P x).chain (keep x) (rows x)
  let Z := fun x => (Q x).window (B x) (ts x)
  let f := fun x (a : (Z x).E) j => Sum.elim (fun _ => false) (fun u => W x u.1 j) a
  have hg := HasClockGraph.window (P := Q) (B := B) h.chain hb ht
  have flags : HasFlags e Z f :=
    HasFlags.window (P := Q) (B := B) (ts := ts) (hw.chain (keep := keep) (rows := rows))
  have hm := HasFlags.solve (P := Z) (W := f) (B := B) flags hg hb bounds η hp hu
  let L := fun x => (((Z x).flagged (f x)).solve (B x) (bounds x) η hp hu).toList
  apply HasMaybe.map hm (fun x => Chains.result (rows x))
  exact HasChains.project (P := fun u : Cursor L => P u.w) (B := fun u => B u.w)
    (keep := fun u => keep u.w) (rows := fun u => rows u.w) (ts := fun u => ts u.w)
    (z := fun u => u.item) (Runs.item _ _ _)

end SAP.Runtime
