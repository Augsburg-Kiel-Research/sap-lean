/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostWindow

@[expose] public section

/-! Padding transitions pass the state unchanged and leave all cells open. -/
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

variable {ts : ∀ x, List (Fin (P x).m)} {t : ∀ x, Fin (P x).m}
    {v : ∀ x, Option (P x).ν}
    {w : ∀ x, Window.Arc (P x).σ (P x).E (P x).m}

theorem HasClockGraph.padded (h : HasClockGraph e P) (hk : Runs e (fun x => (P x).k))
    (hw : Runs e (fun x => (P x).padded (w x))) :
    let Q := fun x => (P x).window (B x) (ts x)
    Runs e (fun x => (Q x).key ((Q x).G.dst (w x))) ∧
    Runs e (fun x => (Q x).G.reward (w x)) ∧
    Runs e (fun x => ((Q x).G.time (w x)).val) ∧
    HasColumns e (fun x => (Q x).G.offer (w x)) ∧
    Runs e (fun x => (Q x).obs ((Q x).A.observe (w x))) := by
  let Q := fun x => (P x).window (B x) (ts x)
  let f := fun x (a : (Q x).E) =>
    ([(Q x).key ((Q x).G.dst a)],(Q x).G.reward a,((Q x).G.time a).val,
      List.ofFn ((Q x).G.offer a),(Q x).obs ((Q x).A.observe a))
  suffices hh : Runs e (fun x => f x (w x)) from
    ⟨(hh.fst.headD h.start).congr (fun _ => rfl),hh.snd.fst,hh.snd.snd.fst,
      hh.snd.snd.snd.fst,hh.snd.snd.snd.snd⟩
  have ha : HasSum e (fun x => (P x).pad) (fun x => (P x).edge) w := hw
  apply ha.byCases f
  · have hm := hk.columns (fun _ _ => true) (Runs.const true)
    exact (Runs.item _ _ _).snd.single.pair ((Runs.const 0).pair
      ((Runs.item _ _ _).fst.pair (hm.capture.pair (.const []))))
  · let d := read (fun x => (w x).getRight?.toList) e (fun x => (P x).edge)
    obtain ⟨hd,hv,ht,ho,hq⟩ := h.info Cursor.w (r := d) (Runs.input _).fst
      (a := fun u => u.item) (Runs.item _ _ _)
    exact hd.single.pair (hv.pair (ht.pair (ho.pair hq.single)))

theorem HasClockGraph.padPermit (h : HasClockGraph e P) (hk : Runs e (fun x => (P x).k))
    (hi : HasJob e (fun x => (P x).D) i) (hv : HasMaybe e (fun x => (P x).obs) v) :
    HasColumns e (fun x c => (v x).elim true (fun r => (P x).A.allow (i x) r c)) := by
  let d := read (fun x => (v x).toList) e (fun x => (P x).obs)
  have hc : HasClockGraph d (fun u => P u.w) := h.capture
  have hj : HasJob d (fun u => (P u.w).D) (fun u => i u.w) := hi.capture
  have hp := hc.permits id (Runs.input d) (v := fun u => u.item) hj (Runs.item _ _ _)
  have hn := hk.columns (fun _ _ => true) (Runs.const true)
  apply (hv.elim hn (fun x t => List.ofFn ((P x).A.allow (i x) t)) hp).congr
  intro x
  dsimp only
  cases v x <;> rfl

end SAP.Runtime
