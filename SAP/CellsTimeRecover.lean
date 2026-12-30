/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeChosen
public import SAP.CellsTimeOk

@[expose] public section

/-! A failed terminal test returns the original explicit answer. -/
namespace SAP.Runtime
open Cells


open Fixed.Config

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → Sheet}
    {C : ∀ x, Fixed.Config (P x).D.X (P x).m (P x).k}
    {l : ∀ x, List (P x).B.Arc}
    {w : ∀ x, Graph.W (P x).D.Label (P x).B.Arc (P x).k}

theorem HasSlots.recover (h : HasSlots e P)
    (hp : ∀ x, (P x).B.Bounds) (hc : HasConfig e (fun x => (P x).D) C)
    (ht : ∀ x, (C x).T = (P x).B.T) (hw : ∀ x, (C x).width = (P x).B.width)
    (hl : Scan e (fun x => (w x).1) (fun x => (P x).arc))
    (hs : HasPicks e (fun x => (P x).D) (fun x => (w x).2)) :
    HasAnswer e (fun x => (P x).D) (fun x =>
      if (C x).ok (w x).2 then (P x).B.read (C x).η (w x) else (P x).B.base) := by
  let p := fun x => (C x).ok (w x).2
  apply Runs.split (hc.ok hs)
  · let v := fun x : Subtype p => x.val
    have hu := h.rebase v (Runs.input _)
    have hv := hc.base v (Runs.input _)
    apply (hu.read (C := fun x => C (v x)) (w := fun x => w (v x))
      (fun x => hp (v x)) hv (fun x => ht (v x)) (fun x => hw (v x))
      (hl.reindex v) (hs.reindex v) (fun x => x.property)).congr
    intro x
    have hx : (C x).ok (w x).2 := x.property
    simp only [v,ite_eq_left hx]
  · apply (h.base.reindex (fun x : {x // ¬ p x} => x.val)).congr
    intro x
    have hx : ¬ (C x).ok (w x).2 := x.property
    simp only [ite_eq_right hx]

end SAP.Runtime
