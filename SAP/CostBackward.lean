/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostAvailable

@[expose] public section

/-! Backward induction stores one row per suffix. Every row entry has a
polynomial bound in the bit length of the initial tables. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

variable [DecidableEq S] [Inhabited S] [Inhabited H]

theorem HasFrame.backward {r : ∀ x, Planner.Row (P x).σ} {m : ∀ x, (P x).Round}
    (h : HasFrame e P m) (k : HasLine e P r) (g : Runs e (fun x => (P x).keys)) :
    HasLine e P (fun x => tabulate (P x).states (fun s => Planner.price (r x) (m x s))) := by
  let l := fun x => (P x).states
  let d := Runtime.read l e (fun x => (P x).key)
  have hl : Scan e l (fun x => (P x).key) := g
  have ha : HasFrame d (fun u => P u.w) (fun u => m u.w) := h.capture
  have hr : HasLine d (fun u => P u.w) (fun u => r u.w) := k.capture
  have hs : Runs d (fun u => (P u.w).key u.item) := Runs.item _ _ _
  have hm := ha.get (s := fun u => u.item) hs
  have hc := hl.map (fun x s => ((P x).key s,Planner.price (r x) (m x s))) (hs.pair (hm.price hr))
  exact hc.congr fun x => by simp only [l,Book.line,tabulate,List.map_map,Function.comp_def]

theorem HasFrame.prepend {l : ∀ x, List (P x).Round} {m : ∀ x, (P x).Round}
    (h : HasFrame e P m) (k : Runs e (fun x => (P x).table (l x)))
    (g : Runs e (fun x => (P x).keys)) :
    Runs e (fun x => (P x).table (m x :: l x)) := by
  have hr : HasLine e P (fun x => (build (P x).terminal (P x).states (l x)).headD []) := by
    apply (k.headD (.const [])).congr
    intro x
    dsimp only [Book.table]
    cases build (P x).terminal (P x).states (l x) <;> rfl
  exact (h.backward hr g).cons k

theorem Available.backward (h : Available e P) :
    Runs e (fun x => (P x).table (P x).stages) := by
  let l := fun x => (P x).stages.reverse
  let work := fun x (u : List (P x).Round) => (P x).table u.reverse
  let d := stepInput l e (fun x => (P x).frame) work
  have hh : Runs d (fun u => work u.w (u.seen ++ [u.item])) := by
    have hm : HasFrame d (fun u => P u.w) (fun u => u.item) := Runs.current
    have hr : Runs d (fun u => (P u.w).table u.seen.reverse) := Runs.before
    exact (hm.prepend (l := fun u => u.seen.reverse) hr h.keys.prior).congr
      fun u => by simp [work]
  have hi : Runs e (fun x => work x []) := h.start.single
  apply (h.steps.reverse.fold work hi hh h.size ?_).congr
  · intro x
    simp [work]
  intro x u hu
  apply Book.table_bits
  obtain ⟨w,hw⟩ := hu
  exact ⟨w.reverse,by rw [← List.reverse_append,hw,List.reverse_reverse]⟩

end SAP.Runtime.Policy
