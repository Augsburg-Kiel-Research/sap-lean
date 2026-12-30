/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostClock

@[expose] public section

/-! Job transitions consult the next slot observation. Slot transitions supply a new observation. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

variable {v : ∀ x, Option (P x).ν}

theorem HasClockGraph.observe (h : HasClockGraph e P) (hk : Runs e (fun x => (P x).k))
    (hi : HasJob e (fun x => (P x).D) i) (hv : HasMaybe e (fun x => (P x).obs) v) :
    HasColumns e (fun x c => (v x).elim false (fun r => (P x).A.allow (i x) r c)) := by
  let d := read (fun x => (v x).toList) e (fun x => (P x).obs)
  have hc : HasClockGraph d (fun u => P u.w) := h.capture
  have hj : HasJob d (fun u => (P u.w).D) (fun u => i u.w) := hi.capture
  have hp := hc.permits id (Runs.input d) (v := fun u => u.item) hj (Runs.item _ _ _)
  have hn := hk.columns (fun _ _ => false) (Runs.const false)
  apply (hv.elim hn (fun x t => List.ofFn ((P x).A.allow (i x) t)) hp).congr
  intro x
  dsimp only
  cases v x <;> rfl

theorem HasClockGraph.rewind (h : HasClockGraph e P) (hk : Runs e (fun x => (P x).k))
    (ha : HasClockArc e P a) (hv : HasMaybe e (fun x => (P x).obs) v) :
    Runs e (fun x => (singletonKey (P x).obs
      ((P x).A.machine.back (j x) (a x) (v x)),
      List.ofFn ((P x).A.machine.test (j x) (a x) (v x)))) := by
  let f := fun x (z : (P x).Arc) => (singletonKey (P x).obs
    ((P x).A.machine.back (j x) z (v x)),
    List.ofFn ((P x).A.machine.test (j x) z (v x)))
  apply HasSum.byCases ha f
  · let d := read (fun x => (a x).getLeft?.toList) e (fun x => (P x).left)
    have hc : HasClockGraph d (fun u => P u.w) := h.capture
    have hj : HasJob d (fun u => (P u.w).D) (fun u => u.item.1) := (Runs.item _ _ _).fst
    have hg : HasMaybe d (fun u => (P u.w).obs) (fun u => v u.w) := hv.capture
    exact hg.pair (hc.observe hk.capture hj hg)
  · let d := read (fun x => (a x).getRight?.toList) e (fun x => (P x).edge)
    have hc : HasClockGraph d (fun u => P u.w) := h.capture
    have hm := (hc.info id (Runs.input d) (a := fun u => u.item) (Runs.item _ _ _)).2.2.2.2
    exact hm.single.pair (hk.columns (fun _ _ => false) (.const false)).capture

end SAP.Runtime
