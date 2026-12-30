/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostClock

@[expose] public section

/-! Recover the destination, reward and permission tests from the two sorts of transitions. -/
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

theorem HasClockGraph.labels (h : HasClockGraph e P) (hb : HasBoard e (fun x => (P x).D) B)
    (ha : HasClockArc e P a) :
    Runs e (fun x => (P x).key ((P x).G.diagram.dst (a x))) ∧
    Runs e (fun x => (P x).G.diagram.reward (a x)) ∧
    HasColumns e (fun x => (P x).G.diagram.limit (a x)) ∧
    HasColumns e (fun x => (P x).G.diagram.allowed (a x)) := by
  let f := fun x (z : (P x).Arc) =>
    ([(P x).key ((P x).G.diagram.dst z)],(P x).G.diagram.reward z,
      List.ofFn ((P x).G.diagram.limit z),List.ofFn ((P x).G.diagram.allowed z))
  suffices hh : Runs e (fun x => f x (a x)) from
    ⟨(hh.fst.headD h.start).congr (fun _ => rfl),hh.snd.fst,hh.snd.snd.fst,hh.snd.snd.snd⟩
  apply HasSum.byCases ha f
  · let L := fun x => (a x).getLeft?.toList
    let d := read L e (fun x => (P x).left)
    have hc : HasClockGraph d (fun u => P u.w) := h.capture
    have hj : HasJob d (fun u => (P u.w).D) (fun u => u.item.1) := (Runs.item _ _ _).fst
    have hm := hb.cols.columns (fun x _ => (P x).m) hb.times.capture
    have hv := hc.allow id (Runs.input d) hj
    exact (Runs.item _ _ _).snd.single.pair ((Runs.const 0).pair (hm.capture.pair hv))
  · let L := fun x => (a x).getRight?.toList
    let d := read L e (fun x => (P x).edge)
    have hc : HasClockGraph d (fun u => P u.w) := h.capture
    have hg : HasBoard d (fun u => (P u.w).D) (fun u => B u.w) := hb.capture
    obtain ⟨hd,hv,ht,ho,_⟩ := hc.info id (Runs.input d) (a := fun u => u.item) (Runs.item _ _ _)
    have hl : HasColumns d (fun u c =>
        if (P u.w).G.offer u.item c then (P u.w).m else ((P u.w).G.time u.item).val) := by
      let g := read (fun u : Cursor L => List.finRange (P u.w).k) d (fun _ c => c.val)
      have hs : HasColumns g (fun z => (P z.w.w).G.offer z.w.item) := ho.capture
      have ha := hs.apply (i := fun z => z.item) (Runs.item _ _ _)
      apply hg.cols.columns
      exact (ha.congr (f' := fun z => decide ((P z.w.w).G.offer z.w.item z.item = true))
        (fun _ => by simp)).branch hg.times.capture ht.capture
    exact hd.single.pair (hv.pair (hl.pair (hg.cols.columns (fun _ _ => false) (.const false))))

end SAP.Runtime
