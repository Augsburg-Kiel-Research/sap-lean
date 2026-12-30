/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowBase

@[expose] public section

/-! Supplying the gain and gap functions to each new marked trial. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

theorem HasFlow.penalty (h : HasFlow e F) :
    Runs e (fun x => Layers.penalty (F x).D.X (F x).m) := by
  have hh := h.timed.times.cast.add (.const 2)
  exact ((hh.mul hh).mul (allJobs h.timed.data).val).add (.const 1)

theorem HasFlow.value (h : HasFlow e F) (hv : HasSol e F v) :
    Runs e (fun x => (F x).L.value (v x)) := by
  have hl : HasNodes e F (fun x => (v x).route) := hv.fst
  have hb : HasAnswer e (fun x => (F x).D) (fun x => (v x).body) := hv.snd
  let c := read (fun x => (v x).route) e (fun x => ⇑(F x).key)
  have hg := Scan.map hl (fun x => (F x).L.gain)
    (h.info Cursor.w (Runs.input c).fst (i := fun u => u.item) (Runs.item _ _ _)).2.2
  exact hg.sum.add (hb.value h.timed.data)

variable [DecidableEq A]

theorem HasFlow.price (h : HasFlow e F) (hg : HasStore e F g)
    (hs : HasEnd e F s) (ht : HasEnd e F t) :
    Runs e (fun x => (F x).L.price (g x) (s x) (t x)) := by
  refine HasMaybe.elim (HasStore.read hg hs ht) h.penalty.neg _ ?_
  let c := read (fun x => (g x (s x) (t x)).toList) e (fun x => (F x).sol)
  have hc : HasFlow c (fun u => F u.w) := h.capture
  exact hc.value (v := fun u => u.item) (Runs.item _ _ _)

theorem HasFlow.program (h : HasFlow e F) (hg : HasStore e F g)
    (hs : HasEnd e F s) (ht : HasEnd e F t) (hn : Runs e n) :
    HasTrial e (fun x => (F x).D) (fun x => (F x).T) (fun x => (F x).key)
      (fun x => (F x).L.program (s x) (t x) (n x) ((F x).L.price (g x))) := by
  refine ⟨h.timed,h.nodes,?_,?_,?_⟩
  · let c := read (fun x => (F x).D.ids) e (fun x => (F x).D.job)
    have hc : HasFlow c (fun u => F u.w) := h.capture
    have hi : HasJob c (fun u => (F u.w).D) (fun u => u.item) := HasJobs.item
    exact h.timed.data.tab _ ((hc.permit.apply hi).and
      (((h.start hs).capture.leN (hc.timed.first.apply hi)).conj
      ((hc.timed.last.apply hi).ltN (h.stop ht).capture)))
  · intro Γ B _ q z hz i hi
    obtain ⟨ha,hb,hc⟩ := h.info q hz hi
    exact ⟨ha,hb.equal (hn.base (p := q) hz),hc⟩
  · intro Γ B _ q z hz i j hi hj
    exact (h.pull q hz).price (g := fun y => g (q y)) (hg.base (p := q) hz)
      (HasMaybe.or hi (p := fun y => s (q y)) (hs.base (p := q) hz))
      (HasMaybe.or hj (p := fun y => t (q y)) (ht.base (p := q) hz))

end Low

end SAP.Runtime
