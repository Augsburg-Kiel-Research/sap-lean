/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeStock

@[expose] public section

/-! # Testing validity of a complete dissection rule -/
namespace SAP.Runtime
set_option synthInstance.maxSize 512
open Dissection
variable {Ω : Type 1} {R A : Type} [Code R] [Code A] [DecidableEq A]
    {e : Ω → R} {P : Ω → Stock A}
    {s t : ∀ x, Region (P x).I} {r : ∀ x, Rule (P x).I}
    {l : ∀ x, List (Region (P x).I)} {ps : ∀ x, Proposals (P x).I}

local instance leg {α : Type} (ok : α → α → Prop)
    [DecidableEq α] [DecidableRel ok] (s : Region α) :
    Decidable (Legal ok s) := by unfold Legal; infer_instance

local instance crs {α : Type} (ok : α → α → Prop)
    [DecidableEq α] [DecidableRel ok] (s t : Region α) :
    Decidable (Cross ok s t) := by unfold Cross; infer_instance

theorem HasRegion.legal (h : HasRegion e P s) :
    Runs e (fun x => decide (Legal (P x).C.ok (s x))) := by
  let c := setRead s e (fun x => (P x).point)
  have hi : HasPoint c (fun u => P u.w) (fun u => u.item) := HasSet.item
  have hs : HasRegion c (fun u => P u.w) (fun u => s u.w) := h.capture
  let d := setRead (fun u => s u.w) c (fun u => (P u.w).point)
  have hj : HasPoint d (fun u => P u.w.w) (fun u => u.item) := HasSet.item
  have hk : HasPoint d (fun u => P u.w.w) (fun u => u.w.item) := hi.capture
  unfold leg Legal
  apply HasSet.forallMem h
  apply HasSet.forallMem hs
  exact (hk.ne hj).imp (hk.ok hj)

theorem HasRegion.cross (h : HasRegion e P s) (k : HasRegion e P t) :
    Runs e (fun x => decide (Cross (P x).C.ok (s x) (t x))) := by
  let c := setRead s e (fun x => (P x).point)
  have hi : HasPoint c (fun u => P u.w) (fun u => u.item) := HasSet.item
  have ht : HasRegion c (fun u => P u.w) (fun u => t u.w) := k.capture
  let d := setRead (fun u => t u.w) c (fun u => (P u.w).point)
  have hj : HasPoint d (fun u => P u.w.w) (fun u => u.item) := HasSet.item
  have hk : HasPoint d (fun u => P u.w.w) (fun u => u.w.item) := hi.capture
  unfold crs Cross
  apply HasSet.forallMem h
  apply HasSet.forallMem ht
  exact (hk.ne hj).conj (hk.ok hj)

omit [DecidableEq A] in
theorem HasRule.fixed (h : HasRule e P r) :
    HasRegion e P (fun x => (r x).fixed) := h.fst

omit [DecidableEq A] in
theorem HasRule.children (h : HasRule e P r) :
    HasSet e (fun x => (P x).region) (fun x => (r x).children) := h.snd

theorem HasRule.permitted (h : HasRule e P r) (k : HasRegion e P s) (g : HasRegions e P l) :
    Runs e (fun x => permitted (P x).C.ok (l x) (s x) (r x)) := by
  let c := setRead (fun x => (r x).children) e (fun x => (P x).region)
  have hb : HasRegion c (fun u => P u.w) (fun u => u.item) := HasSet.item
  have hs : HasRegion c (fun u => P u.w) (fun u => s u.w) := k.capture
  have hf : HasRegion c (fun u => P u.w) (fun u => (r u.w).fixed) := h.fixed.capture
  have hg : HasRegions c (fun u => P u.w) (fun u => l u.w) := g.capture
  have hm := hg.mem (fun u => (P u.w).region.injective) (i := fun u => u.item) hb
  have hc : HasSet c (fun u => (P u.w).region) (fun u => (r u.w).children) := h.children.capture
  let d := setRead (fun u => (r u.w).children) c (fun u => (P u.w).region)
  have hi : HasRegion d (fun u => P u.w.w) (fun u => u.w.item) := hb.capture
  have hj : HasRegion d (fun u => P u.w.w) (fun u => u.item) := HasSet.item
  unfold Dissection.permitted
  apply Runs.conj (HasSet.subset h.fixed k)
  apply Runs.conj h.fixed.legal
  apply Runs.conj
  · apply HasSet.forallMem h.children
    exact (HasSet.subset hb hs).conj (hm.conj (hf.cross hb))
  · apply HasSet.forallMem h.children
    apply HasSet.forallMem hc
    exact (HasSet.eq hi hj).compl.imp (hi.cross hj)

theorem HasOffers.compile (h : HasOffers e P ps) (k : HasRegion e P s) (g : HasRegions e P l) :
    HasRules e P (fun x => compile (P x).C.ok (l x) (ps x) (s x)) := by
  let c := read ps e (fun x => (P x).offer)
  have hr : HasRule c (fun u => P u.w) (fun u => u.item.2) :=
    (Runs.item ps e (fun x => (P x).offer)).snd
  have hb : HasRegion c (fun u => P u.w) (fun u => u.item.1) :=
    (Runs.item ps e (fun x => (P x).offer)).fst
  have hs : HasRegion c (fun u => P u.w) (fun u => s u.w) := k.capture
  have hg : HasRegions c (fun u => P u.w) (fun u => l u.w) := g.capture
  have ht := h.filter (fun x p => decide (p.1 = s x) &&
    permitted (P x).C.ok (l x) (s x) p.2)
    ((HasSet.eq hb hs).and (hr.permitted hs hg))
  apply Scan.mapTo ht (fun _ => Prod.snd)
  exact (Runs.item _ e (fun x => (P x).offer)).snd

end SAP.Runtime
