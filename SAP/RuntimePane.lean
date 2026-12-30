/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeThird
public import SAP.Pane

@[expose] public section

/-! # General two-window pane lookup and optimization -/
namespace SAP.Runtime
open Dissection Contact.Drawing
set_option synthInstance.maxSize 512
variable {Ω : Type 1} {R A : Type} [Code R] [Code A] [DecidableEq A]
    {e : Ω → R} {P : Ω → Stock A}


variable {l : ∀ x, List (P x).I} {s t : ∀ x, List (Region (P x).I)}


theorem HasPoints.frame (h : HasPoints e P l) :
    HasDisk e P (fun x => Pane.frame (l x)) :=
  (Scan.toSet h).pair (HasSet.empty (a := fun x => (P x).point))

theorem HasRegions.exclude (h : HasRegions e P s) (k : HasRegions e P t) :
    HasDisks e P (fun x => Trace.pairs Pane.exclude (s x) (t x)) := by
  let c := read s e (fun x => (P x).region)
  let d := read (fun u => t u.w) c (fun u => (P u.w).region)
  have hu : HasRegion c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasRegion d (fun u => P u.w.w) (fun u => u.w.item) := hu.capture
  have ht : HasRegion d (fun u => P u.w.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.bind h
  apply Scan.mapTo k.capture
  exact (HasSet.diff hs ht).pair ht

structure HasPane (e : Ω → R) (F : Ω → Pane) : Prop where
  mark : HasWindow e (fun x => (F x).mark)
  rect : HasWindow e (fun x => (F x).rect)
  post : HasWindow e (fun x => (F x).post)

theorem HasPoints.solve (h : HasPoints e P l) (hd : HasInput e (fun x => (P x).D))
    (F : ∀ x, (P x).I → Pane)
    (hf : HasPane (read l e (fun x => (P x).point)) (fun u => F u.w u.item))
    (k b m d : ℕ) :
    HasAnswer e (fun x => (P x).D) (fun x => (Pane.menu (l x) (F x) k b m d).solve
      (P x).C (Pane.frame (l x))) := by
  let M := fun x => Pane.menu (l x) (F x) k b m d
  have marked := h.windows (fun x i => (F x i).mark) hf.mark
  have body := h.windows (fun x i => (F x i).rect) hf.rect
  have bar := h.windows (fun x i => (F x i).post) hf.post
  have disks : HasDisks e P (fun x => (M x).disks) :=
    Scan.cons ((marked.unions k).exclude ((body.union bar).unions b)) h.frame
  exact menu_solve (P := P) (M := M) hd h disks h.frame m d (fun _ => rfl) (fun _ => rfl)

end SAP.Runtime
