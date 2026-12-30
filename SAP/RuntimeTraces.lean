/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeProposals

@[expose] public section

/-! # Threshold traces and windows are computable without the target dissection -/
namespace SAP.Runtime
open Dissection Contact.Drawing
set_option synthInstance.maxSize 512
variable {Ω : Type 1} {R A : Type} [Code R] [Code A] [DecidableEq A]
    {e : Ω → R} {P : Ω → Stock A}


variable {l : ∀ x, List (P x).I} {s t : ∀ x, List (Region (P x).I)}

theorem HasPoints.initial (h : HasPoints e P l) (f : ∀ x, (P x).I → ℚ)
    (k : Runs (read l e (fun x => (P x).point)) (fun u => f u.w u.item)) :
    HasRegions e P (fun x => Trace.initial (l x) (f x)) := by
  let c := read l e (fun x => (P x).point)
  let d := read (fun u => l u.w) c (fun u => (P u.w).point)
  have hu : HasPoints c (fun u => P u.w) (fun u => l u.w) := h.capture
  have hf : Runs d (fun u => f u.w.w u.item) := by
    let proj := fun u : Cursor (fun u : Cursor l => l u.w) =>
      (⟨u.w.w,u.item,u.mem⟩ : Cursor l)
    exact k.base (p := proj) ((Runs.input d).fst.fst.pair (Runs.input d).snd)
  have ht := hu.filter (fun u i => decide (f u.w i ≤ f u.w u.item)) (hf.le k.capture)
  apply Scan.cons _ (HasSet.empty (e := e) (a := fun x => (P x).point))
  apply Scan.mapTo h
  apply (Scan.toSet (a := fun u => (P u.w).point) ht).congr
  intro u
  apply congrArg (pack (P u.w).point)
  ext
  simp

theorem HasRegions.inter (h : HasRegions e P s) (k : HasRegions e P t) :
    HasRegions e P (fun x => Trace.pairs (· ∩ ·) (s x) (t x)) := by
  let c := read s e (fun x => (P x).region)
  let d := read (fun u => t u.w) c (fun u => (P u.w).region)
  have hu : HasRegion c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasRegion d (fun u => P u.w.w) (fun u => u.w.item) := hu.capture
  have ht : HasRegion d (fun u => P u.w.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.bind h
  apply Scan.mapTo k.capture
  exact HasSet.inter hs ht

theorem HasRegions.union (h : HasRegions e P s) (k : HasRegions e P t) :
    HasRegions e P (fun x => Trace.pairs (· ∪ ·) (s x) (t x)) := by
  let c := read s e (fun x => (P x).region)
  let d := read (fun u => t u.w) c (fun u => (P u.w).region)
  have hu : HasRegion c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasRegion d (fun u => P u.w.w) (fun u => u.w.item) := hu.capture
  have ht : HasRegion d (fun u => P u.w.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.bind h
  apply Scan.mapTo k.capture
  exact HasSet.union hs ht

theorem HasRegions.unions (h : HasRegions e P s) (k : ℕ) :
    HasRegions e P (fun x => Trace.unions (s x) k) := by
  let c := read (fun x => subsets (s x) k) e (fun x => pack (P x).region)
  have ht : HasSet c (fun u => (P u.w).region) (fun u => u.item) := Runs.item _ _ _
  apply Scan.mapTo (Scan.subsets h k)
  exact HasSet.biUnion ht (b := fun u => (P u.w).point) (fun _ => id) HasSet.item

abbrev HasWindow (e : Ω → R) (w : Ω → Window) :=
  Runs e (fun x => ((w x).x.lo,(w x).x.hi,(w x).y.lo,(w x).y.hi))

theorem HasPoints.windows (h : HasPoints e P l) (f : ∀ x, (P x).I → Window)
    (k : HasWindow (read l e (fun x => (P x).point)) (fun u => f u.w u.item)) :
    HasRegions e P (fun x => traces (l x) (f x)) :=
  ((h.initial (fun x i => (f x i).x.lo) k.fst).inter
    (h.initial (fun x i => -(f x i).x.hi) k.snd.fst.neg)).inter
    ((h.initial (fun x i => (f x i).y.lo) k.snd.snd.fst).inter
    (h.initial (fun x i => -(f x i).y.hi) k.snd.snd.snd.neg))

end SAP.Runtime
