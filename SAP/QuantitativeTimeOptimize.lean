/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimePickAnswer
public import SAP.QuantitativeTimePickSelect

@[expose] public section

/-! The complete dissection search for the unknown rows. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Path.Sweep
set_option synthInstance.maxSize 8192
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}
variable {i j : ∀ x, Pick (D x)}
    {U : ∀ x, Finset (Pick (D x))}
attribute [local irreducible] Path.Board.run
set_option maxHeartbeats 650000

theorem Timing.search (h : Timing e D T) (hk : HasTab e D k)
    (hu : Choices e D u) (hr : Rationals e r) :
    HasAnswer e D (fun x => Path.Sweep.search (T x) (k x) (u x) (r x)) := by
  have hh := h.routeSearch hk hu hr
  have he : Edges e D (fun x => (board (T x) (k x) (u x) (r x)).routeOf) := by
    apply hh.route.congr
    intro x
    apply congrArg (pack _)
    ext i
    simp only [Path.Board.routeOf,mem_image]
  exact join h.data (he.explicit h.data) (hh.pathAnswer h.data T k u r)

theorem Timing.optimize (h : Timing e D T) (hk : HasTab e D k) :
    HasAnswer e D (fun x => Path.Sweep.optimize (T x) (k x)) :=
  h.search hk (positions h.data) (widths h.data)

end Low

end SAP.Runtime
