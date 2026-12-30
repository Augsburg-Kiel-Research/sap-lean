/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostHistory

@[expose] public section

/-! Only the one realized history is needed for the two conditional
moment penalties. All products use binary rational arithmetic. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

variable [DecidableEq J] {l : ∀ x, (P x).History}
    {a : ∀ x, (P x).Choice} {j : ∀ x, (P x).β}

theorem HasPlay.mult {v : ∀ x, (P x).Play} (h : HasPlay e P v)
    (k : Runs e (fun x => (P x).ref (j x))) :
    Runs e (fun x => (P x).mult (v x).1 (v x).2 (j x)) := by
  have hc : Runs e (fun x => (P x).vector (v x).1 (v x).2) := by
    apply (h.snd.test.branch h.fst.snd.snd.fst.fst h.fst.snd.snd.fst.snd).congr
    intro x
    exact decide_apply ((P x).vector (v x).1) (v x).2
  apply ((hc.lookup k).getD (.const 0)).congr
  intro x
  rw [Book.vector,get_value _ _ _ ((P x).every _)]
  rfl

theorem HasHistory.weights (h : HasHistory e P l)
    (k : Runs e (fun x => (P x).ref (j x))) :
    Runs e (fun x => (P x).weights (l x) (j x)) := by
  let d := Runtime.read l e (fun x => (P x).record)
  have hc : HasPlay d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  exact (Scan.map h (fun x p => (P x).mult p.1 p.2 (j x))
    (hc.mult (j := fun u : Cursor l => j u.w) k.capture)).prod

theorem HasHistory.penalty (h : HasHistory e P l)
    (g : Runs e (fun x => (P x).coords.map (P x).ref)) :
    Runs e (fun x => ∑ j, (P x).weights (l x) j) := by
  let c := fun x => (P x).coords
  let d := Runtime.read c e (fun x => (P x).ref)
  have hl : HasHistory d (fun u => P u.w) (fun u => l u.w) := h.capture
  have hc : Scan e c (fun x => (P x).ref) := g
  apply (hc.map (fun x => (P x).weights (l x))
    (hl.weights (j := fun u : Cursor c => u.item) (Runs.item _ _ _))).sum.congr
  intro x
  have he := List.sum_toFinset ((P x).weights (l x)) (P x).once
  rw [show (P x).coords.toFinset = Finset.univ by ext; simp [(P x).every]] at he
  exact he.symm

end SAP.Runtime.Policy
