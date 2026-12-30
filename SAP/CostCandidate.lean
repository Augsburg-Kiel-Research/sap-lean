/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostGood
public import SAP.RuntimeOutput
public import SAP.CostBoard

@[expose] public section

/-! One profit guess, including the fallback if the planner returns an invalid trace. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

variable {m : Ω → ℕ} (B : ∀ x, Board (P x).D.X (m x) (P x).k)
    {C : ∀ x, Fixed.Config (P x).D.X (m x) (P x).k}
    {w : ∀ x, (P x).Path}

variable [DecidableEq S] [DecidableEq F] [∀ x, DecidableEq (P x).E]

theorem HasNet.candidate (h : HasNet e P) (hb : HasBoard e (fun x => (P x).D) B)
    (hp : ∀ x, (B x).Bounds) (hc : HasConfig e (fun x => (P x).D) C)
    (ht : ∀ x, (C x).T = (B x).T) (hw : ∀ x, (C x).width = (B x).width) :
    HasSolution e P (fun x => (P x).N.candidate (B x) (C x)) := by
  let w := fun x => (Graph.play (C x) ((P x).N.graph (B x).T)).1
  have ha := h.arena (fun x => (B x).T) hb.ids
  have hx := ha.play (m := m) (C := C) hc
  have hm : HasTrace e P w := by
    apply hx.congr
    intro x
    rfl
  let cond := fun x => (P x).N.good (B x) (C x) (w x)
  have hg := hm.good B h hc ht
  apply Runs.split (p := cond) hg
  · let p : Subtype cond → Ω := Subtype.val
    have hh : HasTrace (fun u => e (p u)) (fun u => P (p u)) (fun u => w (p u)) := hm.reindex p
    have hu := hh.placed (fun u => B (p u)) (hc.base p (Runs.input _))
      (fun u => ht _) (fun u => hw _) (hb.lo.reindex p) (fun u => hp _) (fun u => u.property.1)
    apply hu.congr
    intro u
    exact congrArg (P u).output (ite_eq_left u.property).symm
  · apply ((h.fallback B hb.ids).reindex Subtype.val).congr
    intro u
    exact congrArg (P u).output (ite_eq_right u.property).symm

end SAP.Runtime
