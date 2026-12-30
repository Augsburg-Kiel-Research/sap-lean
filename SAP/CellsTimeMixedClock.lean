/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedRule
public import SAP.CellsTimeMixedEdges
public import SAP.CellsTimeFlaggedRun

@[expose] public section

/-! Building the local two-witness path problem at a fixed pair of boundary states. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}

theorem HasMixed.clock (h : HasMixed e P) (hg : Runs e g)
    (hs : HasMixKey e P s) (ht : HasMixKey e P t) :
    HasClockGraph e (fun x => (P x).clock (g x) (s x) (t x)) where
  start := hs
  vertices := h.vertices
  accept p _ q v hv := by
    classical
    have hu : HasMixKey _ (fun x => P (p x)) v := hv
    apply (hu.equal (ht.base (p := p) q)).congr
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (P (p x)).key.injective.eq_iff
  edges p _ q u v hu hv := (h.base p q).edges (u := u) (s := v) hu hv
  info p _ q b hb := by
    have hc := h.base p q
    have ha : HasMixArc _ (fun x => P (p x)) b := hb
    exact ⟨ha.right hc,ha.charge hc,ha.time,ha.offer hc (hg.base (p := p) q),.const false⟩
  allow p _ q i hi := by
    have hc := h.base p q
    have hj : HasJob _ (fun x => (P (p x)).D) i := hi
    apply (hc.palette (hg.base (p := p) q)).count.columns
    exact (hj.height.le hc.radius).capture
  states := Runs.const [false,true]
  permits p _ q i v hi hv := by
    apply ((h.base p q).palette (hg.base (p := p) q)).count.columns
    exact Runs.const true

theorem HasMixed.flagged (h : HasMixed e P) (hg : Runs e g) :
    HasFlags e (fun x => (P x).clock (g x) (s x) (t x))
      (fun x => ((P x).L (g x)).test) where
  info p _ q b hb := by
    have ha : HasMixArc _ (fun x => P (p x)) b := hb
    exact ha.flags (h.base p q) (hg.base (p := p) q)

theorem HasMixed.chain (h : HasMixed e P) (hg : Runs e g)
    (hs : HasMixKey e P s) (ht : HasMixKey e P t) (hr : HasMixRows e P rs) :
    HasChains e (fun x => (P x).clock (g x) (s x) (t x))
      (fun x => ((P x).L (g x)).keep) (fun x => rows (P x).D.X (rs x)) where
  clock := h.clock hg hs ht
  keepEdge p _ q b hb := by
    have ha : HasMixArc _ (fun x => P (p x)) b := hb
    exact ha.keep (h.base p q) (hg.base (p := p) q)
  lines := by
    let c := read rs e (fun x => (P x).saved)
    have hc : HasMixRow c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
    have hb : HasAnswer c (fun u => (P u.w).D) (fun u => u.item.body) := hc.snd.snd
    apply (Scan.map hr (fun x r => (((P x).clock (g x) (s x) (t x)).line (r.row (P x).D.X)))
      (hc.fst.pair (hc.snd.fst.pair (hb.value h.schedule.data.capture)))).congr
    intro x
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [rows]

end SAP.Runtime
