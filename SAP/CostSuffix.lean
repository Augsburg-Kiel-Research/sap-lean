/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostObserver

@[expose] public section

/-! The optional summary at the first state imposes no condition. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → Observer S F V}

variable {i : ∀ x, (P x).G.D.Label} {s : ∀ x, (P x).joint.σ}
    {a : ∀ x, (P x).joint.E} {v : ∀ x, (P x).ν} {z : ∀ x, Option (P x).ν}

theorem HasObserver.vertices (h : HasObserver e P) :
    Scan e (fun x => (P x).joint.G.vertices) (fun x => (P x).joint.key) := by
  have hs : Scan e (fun x => (P x).A.states.map some) (fun x => (P x).code) :=
    Scan.mapTo h.states _ _ (Runs.item _ _ _).single
  exact h.chart.vertices.product (Scan.cons hs (i := fun _ => none) (.const []))

variable [DecidableEq V]

omit [Code S] [Code F] in
theorem HasObserver.matchState (hz : HasMaybe e (fun x => (P x).obs) z)
    (hv : Runs e (fun x => (P x).obs (v x))) :
    Runs e (fun x => decide (∀ t ∈ z x, t = v x)) := by
  apply ((hz.equal (.const [])).or (hz.equal hv.single)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  dsimp only
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  cases z x <;> simp

theorem HasObserver.accept (h : HasObserver e P) (hs : HasSite e (fun x => (P x).joint) s) :
    Runs e (fun x => (P x).joint.G.accepts (s x)) := by
  have ha := h.chart.accept id (Runs.input e) (s := fun x => (s x).1) hs.fst
  exact ha.and (HasObserver.matchState (P := P) (z := fun x => (s x).2)
    (v := fun x => (P x).A.last) hs.snd h.last)

theorem HasObserver.edges (h : HasObserver e P)
    (hi : HasJob e (fun x => (P x).G.D) i) (hs : HasSite e (fun x => (P x).joint) s) :
    Scan e (fun x => (P x).joint.G.edges (i x) (s x)) (fun x => (P x).joint.edge) := by
  have he := h.chart.edges id (Runs.input e) (s := fun x => (s x).1) hi hs.fst
  let L := fun x => (P x).G.G.edges (i x) (s x).1 ×ˢ (P x).A.states
  let d := read L e (fun x a => ((P x).G.edge a.1,(P x).obs a.2))
  have hj : HasJob d (fun u => (P u.w).G.D) (fun u => i u.w) := hi.capture
  have hz : HasMaybe d (fun u => (P u.w).obs) (fun u => (s u.w).2) := hs.snd.capture
  have hm := h.step Cursor.w (r := d) (Runs.input _).fst (i := fun u => i u.w)
    (a := fun u => u.item.1) (v := fun u => u.item.2) hj (Runs.item _ _ _).fst (Runs.item _ _ _).snd
  have hb := HasObserver.matchState (P := fun u : Cursor L => P u.w)
    (v := fun u => (P u.w).A.back (i u.w) u.item.1 u.item.2) hz hm.1
  apply Scan.options (he.product h.states)
  apply (hb.branch (hj.pair (Runs.item _ _ _)).single (Runs.const [])).congr
  intro u
  dsimp only
  split <;> rfl

end SAP.Runtime
