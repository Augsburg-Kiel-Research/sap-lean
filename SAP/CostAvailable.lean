/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostTableBits

@[expose] public section

/-! The machine sees only arrays of state keys, scores, multipliers
and update records. The mathematical states need no uniform type. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

structure Available (e : Ω → R) (P : Ω → Book S J H) : Prop where
  keys : Runs e (fun x => (P x).keys)
  frames : Runs e (fun x => (P x).frames)
  start : Runs e (fun x => (P x).start)
  coords : Runs e (fun x => (P x).coords.map (P x).ref)
  cost : Runs e (fun x => (P x).cost)

namespace Available
variable (h : Available e P)
include h

theorem states : Scan e (fun x => (P x).states) (fun x => (P x).key) := h.keys

theorem steps : Scan e (fun x => (P x).stages) (fun x => (P x).frame) := h.frames

theorem size : Bound e (fun x => (P x).tableSize) := by
  have hh : Runs e (fun x => (P x).pool) := inputTime h.start h.frames
  have hb : Runs e (fun x => digits (P x).pool) :=
    hh.length.times (hh.count.plus (.const 1))
  have h₁ := (Scan.count h.steps).plus (.const 1)
  have hc : Runs e (fun x => sizeBound (P x).stages.length (digits (P x).pool)) :=
    (((Runs.const 2).times ((((hb.plus (.const 1)).times h₁).plus hb).plus (.const 1))).plus
      ((hb.times h₁).plus (.const 1))).plus (.const 3)
  have he : Runs e (fun x => (P x).cellSize) :=
    (((Runs.const 2).times h.keys.length).plus (.const 1)).plus hc
  have hr := (Scan.count h.states).times (((Runs.const 2).times he).plus (.const 1))
  exact (h₁.times (((Runs.const 2).times hr).plus (.const 1))).bound

theorem reindex {Γ : Type*} {R' : Type} [Code R'] (u : Γ → Ω) {d : Γ → R'}
    (k : Runs d (fun x => e (u x))) : Available d (fun x => P (u x)) :=
  ⟨h.keys.base k,h.frames.base k,h.start.base k,h.coords.base k,h.cost.base k⟩

end Available
end SAP.Runtime.Policy
