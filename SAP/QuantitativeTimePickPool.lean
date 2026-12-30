/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimePick
public import SAP.QuantitativeTimeEdgeMenu

@[expose] public section

/-! Generating the choices on each feasible step of the route. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Path.Sweep
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}
variable {i j : ∀ x, Pick (D x)}
    {U : ∀ x, Finset (Pick (D x))}


theorem HasPick.allowed (hi : HasPick e D i) (ht : Timing e D T) (hk : HasTab e D k)
    (u : ∀ x, Finset (Choice (D x))) (r : Ω → Finset ℚ) :
    Runs e (fun x => decide (∀ a ∈ Path.name (i x),
      (board (T x) (k x) (u x) (r x)).Allowed a (Path.step (i x)))) := by
  let c := read (fun x => (Path.name (i x)).toList) e (fun x => (D x).job)
  have hc : Timing c (fun u => D u.w) (fun u => T u.w) := ht.capture
  have hg : HasTab c (fun u => D u.w) (fun u => k u.w) := hk.capture
  have hh : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  apply (hi.name.elim (.const true) (fun x a => decide
    ((board (T x) (k x) (u x) (r x)).Allowed a (Path.step (i x)))) ?_).congr
  · intro x
    apply Bool.eq_iff_iff.mpr
    cases Path.name (i x) <;> simp
  · unfold Path.Board.Allowed Path.Board.Active
    exact (hg.apply hh).test.conj ((((hc.first.apply hh).leN hi.edge.time.capture).conj
      (hi.edge.time.capture.leN (hc.last.apply hh))).conj (hh.height.le hi.edge.level.capture))

theorem names (h : HasInput e D) :
    HasSet e (fun x => singletonKey (D x).key) (fun x => Path.Board.names (ι := (D x).Label)) :=
  HasSet.insert (HasSet.image (allJobs h) _ Jobs.item.single) (.const [])

theorem Timing.pool (h : Timing e D T) (hk : HasTab e D k)
    (hu : Choices e D u) (hr : Rationals e r) :
    Picks e D (fun x => (board (T x) (k x) (u x) (r x)).pool) := by
  have base := HasSet.pairs (h.edges hk hu hr) (names h.data)
  let pairs := fun x => Path.Sweep.edges (T x) (k x) (u x) (r x) ×ˢ Path.Board.names (ι := (D x).Label)
  have hp : Picks e D (fun x => (pairs x).map toLex.toEmbedding) := by
    apply (HasSet.image base (b := fun x => label (D x)) (fun _ => toLex) HasSet.item).congr
    intro x
    apply congrArg (pack _)
    ext i
    simp only [mem_image,mem_map]
    rfl
  refine HasSet.filter hp (fun x i => ∀ a ∈ Path.name i,
    (board (T x) (k x) (u x) (r x)).Allowed a (Path.step i)) ?_
  exact Picks.item.allowed h.capture hk.capture (fun y => u y.w) (fun y => r y.w)

end Low

end SAP.Runtime
