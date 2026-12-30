/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionBoard

@[expose] public section

/-! All bent locations can be generated without running any interval optimizer. -/
namespace SAP.Runtime
open Cells


open Position

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Tiny.Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}
    {V : Ω → Plan} {p : Ω → Place} {U : Ω → Span}

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)

def positionPanels (V : Plan) (r : ℚ) (a : ℕ) (g : ℤ) :=
  (List.finRange (palette r a g).card).map
    fun t => ((Layer.board T r a g V).lo t,(Layer.board T r a g V).width t)

def positionRange (V : Plan) (r : ℚ) (a : ℕ) (s : ℕ) :=
  (consecutive (-(s:ℤ)) (s+1)).map (D.positionPanels T V r a)

theorem positionPanel_bits (V : Plan) (r : ℚ) (a s : ℕ) {g : ℤ} (hg : -(s:ℤ) ≤ g) (ht : g < (s:ℤ)+1)
    (t : Fin (palette r a g).card) :
    bits ((Layer.board T r a g V).lo t,(Layer.board T r a g V).width t) ≤
      bits (D.positionRange T V r a s) := by
  have hh : g ∈ consecutive (-(s:ℤ)) (s+1) := by
    rw [← List.mem_toFinset,consecutive_set,Finset.mem_Ico]
    exact ⟨hg,ht⟩
  apply le_trans _ (bits_mem (List.mem_map_of_mem hh (f := D.positionPanels T V r a)))
  exact bits_mem (List.mem_map_of_mem (List.mem_finRange t))

end Source

theorem HasSchedule.positionPanels (h : HasSchedule e D T) (hv : HasPlan e V) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) :
    Runs e (fun x => (D x).positionPanels (T x) (V x) (r x) (a x) (g x)) := by
  let I := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let q := fun x i => (Layer.index (r x) (a x) (g x) i).val
  let v := read I e (fun x i => positionCode (q x i))
  have hp : HasPositionPlace v (fun z => q z.w z.item) := Runs.item _ _ _
  apply Scan.map (hr.positionPalette ha hg)
  exact (hp.lo hv.capture h.data.capacity.capture).pair (hp.actual hv.capture)

theorem HasSchedule.positionRange (h : HasSchedule e D T) (hv : HasPlan e V) (hr : Runs e r)
    (ha : Runs e a) {s : Ω → ℕ} (hs : Runs e s) :
    Runs e (fun x => (D x).positionRange (T x) (V x) (r x) (a x) (s x)) := by
  let z := fun x => consecutive (-(s x : ℤ)) (s x+1)
  let c := read z e (fun _ i => i)
  have hc : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  apply (hs.intCast.minusZ.consecutiveZ (hs.intCast.addZ (.const 1))).select
  exact hc.positionPanels hv.capture hr.capture ha.capture Runs.slot

end SAP.Runtime
