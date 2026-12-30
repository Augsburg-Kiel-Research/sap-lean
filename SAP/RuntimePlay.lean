/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeFixed

@[expose] public section

/-! # Solving a complete fixed-path planner on binary rational data -/
namespace SAP.Runtime
open Cells Policy Cells.Planner
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}




theorem HasConfig.fixedFrame (h : HasConfig e D C) (hi : HasJob e D i) :
    Runs e (fun x => ((D x).fixedBook (C x)).frame ((C x).stage (i x))) := by
  let l := fun x => RecordState.states (C x).n (m x) (k x)
  let r := read l e (fun x => Clocks.state (C x).n (m x) (k x))
  have hr : HasConfig r (fun u => D u.w) (fun u => C u.w) := h.capture
  have hj : HasJob r (fun u => D u.w) (fun u => i u.w) := hi.capture
  have ht : HasClocks r (fun u => u.item.val) := Runs.item _ _ _
  have none := h.fixedSkip (s := fun _ => none) (.const [])
  have skip := hr.fixedSkip (s := fun u => some u.item) ht.single
  have rows := h.states.map (fun x s =>
      (clockKey (C x) (some s),
        ((C x).choices s.val (i x)).map ((D x).fixedBook (C x)).card ++
          [((D x).fixedBook (C x)).card (fixed 0 (some s) id)]))
    (ht.single.pair ((hr.fixedChoices ht hj).append skip.single))
  apply (((Runs.const ([] : List ClockCode)).pair none.single).cons rows).congr
  intro x
  simp only [Book.frame,Book.menu,Source.fixedBook,Fixed.Config.states,List.map_cons,
    List.map_map,Function.comp_def,Fixed.Config.stage,leaves_options,List.map_append]
  rfl

theorem HasConfig.fixedAvailable (h : HasConfig e D C) :
    Available e (fun x => (D x).fixedBook (C x)) := by
  let l := fun x => (C x).T.ids.reverse
  let r := read l e (fun x => (D x).job)
  have hr : HasConfig r (fun u => D u.w) (fun u => C u.w) := h.capture
  have hj : HasJob r (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have rows := h.states.map
    (fun x s => clockKey (C x) (some s)) (Runs.item _ _ _).single
  refine ⟨?_,?_,?_,h.data.coords h.cols,h.cost⟩
  · apply ((Runs.const ([] : List ClockCode)).cons rows).congr
    intro x
    simp only [Book.keys,Source.fixedBook,Fixed.Config.states,List.map_cons,List.map_map]
    rfl
  · apply Scan.mapTo h.ids.rev
    exact hr.fixedFrame hj
  · have vals := h.states.map (fun x s => (clockKey (C x) (some s),(0 : ℚ)))
      ((Runs.item _ _ _).single.pair (.const 0))
    apply (((Runs.const ([] : List ClockCode)).pair h.value.neg).cons vals).congr
    intro x
    simp only [Book.start,Book.line,tabulate,Source.fixedBook,Fixed.Config.states,
      List.map_cons,List.map_map]
    rfl

theorem HasConfig.executePath (h : HasConfig e D C) :
    Runs e (fun x => (D x).picks (k x) (C x).executePath.1) :=
  h.fixedAvailable.output (s := fun x => (C x).initial) h.initial (fun _ => [])
    (fun x => (D x).picks (k x)) id (Runs.input _) (fun x => (D x).fixed_emits (C x))
    (fun _ => rfl)

end SAP.Runtime
