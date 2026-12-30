/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostRaw
public import SAP.CellsTimeOk
public import SAP.CellsTimeBoxed

@[expose] public section

/-! Validating a completed planner history and packing the accepted jobs. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

variable {m : Ω → ℕ} (B : ∀ x, Board (P x).D.X (m x) (P x).k)
    {C : ∀ x, Fixed.Config (P x).D.X (m x) (P x).k}
    {w : ∀ x, (P x).Path}

omit [Code S] in
theorem HasTrace.picks (h : HasTrace e P w) :
    HasPicks e (fun x => (P x).D) (fun x => (w x).2) := h.snd

omit [Code S] in
theorem HasTrace.placed (h : HasTrace e P w) (hc : HasConfig e (fun x => (P x).D) C)
    (ht : ∀ x, (C x).T = (B x).T) (hw : ∀ x, (C x).width = (B x).width)
    (hb : HasColumns e (fun x => (B x).lo)) (hp : ∀ x, (B x).Bounds)
    (ho : ∀ x, (C x).ok (w x).2) :
    HasSolution e P (fun x => Network.placed (B x) (C x).η (w x)) :=
  h.raw.pair ((h.picks.assignments hc.data).pair (hc.boxed ht hw hb hp h.picks ho))

theorem HasTrace.good [DecidableEq F] [∀ x, DecidableEq (P x).E]
    (h : HasTrace e P w) (hn : HasNet e P) (hc : HasConfig e (fun x => (P x).D) C)
    (ht : ∀ x, (C x).T = (B x).T) :
    Runs e (fun x => decide ((P x).N.good (B x) (C x) (w x))) := by
  have ids : HasJobs e (fun x => (P x).D) (fun x => (B x).T.ids) :=
    hc.ids.congr fun x => by simp only [ht]
  have lasts : HasTab e (fun x => (P x).D) (fun x => (B x).T.last) :=
    hc.last.congr fun x => by simp only [ht]
  have hr := hn.check ids.rev hn.start h.raw
  let d := read (fun x => (w x).2) e (fun x => (P x).D.pick (P x).k)
  have hg : HasNet d (fun u => P u.w) := hn.capture
  have hj : HasJob d (fun u => (P u.w).D) (fun u => u.item.1) := (Runs.item _ _ _).fst
  have hl : HasTab d (fun u => (P u.w).D) (fun u => (B u.w).T.last) := lasts.capture
  have hx := hg.permitted (Ω := Cursor (fun x => (w x).2)) (m := fun u => m u.w) (fun u => (B u.w).T) (i := fun u => u.item.1)
    (c := fun u => u.item.2) (l := fun u => (B u.w).T.ids.reverse)
    (p := fun u => Network.raw (w u.w)) ids.rev.capture h.raw.capture
    hj (Runs.item _ _ _).snd (hl.apply hj)
  apply (hc.ok h.picks).conj
  apply hr.conj
  apply (Scan.all h.picks (fun x p => (P x).N.permitted (B x).T p.1 p.2
    (B x).T.ids.reverse (Network.raw (w x))) hx).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

end SAP.Runtime
