/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEdgeTest

@[expose] public section

/-! Polynomial generation of the full menu of edges, widths and explicit placements. -/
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
set_option maxHeartbeats 800000
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}

theorem Choices.records (h : Choices e D u) :
    HasSet e (fun x => listCode (mark (D x))) (fun x => Path.Sweep.records (u x)) := by
  refine HasSet.insert (HasSet.union (HasSet.image h _ ?_)
    (HasSet.image (HasSet.pairs h h) _ ?_)) (.const [])
  · exact Choices.item.single
  · exact HasSet.item.fst.cons HasSet.item.snd.single

theorem raw_edges (h : Runs e m)
    (hu : Choices e D u) (hr : Rationals e r) :
    Edges e D (fun x => ((range (m x) ×ˢ (r x ×ˢ Path.Sweep.records (u x))).image
      fun p => toLex (p.1,toLex p.2))) :=
    HasSet.image (HasSet.pairs h.asRange (HasSet.pairs hr hu.records)) _ HasSet.item


theorem Timing.edges (h : Timing e D T) (hk : HasTab e D k)
    (hu : Choices e D u) (hr : Rationals e r) :
    Edges e D (fun x => Path.Sweep.edges (T x) (k x) (u x) (r x)) := by
  let l := fun x => ((range (m x) ×ˢ (r x ×ˢ Path.Sweep.records (u x))).image
    fun p => toLex (p.1,toLex p.2))
  have hb : Edges e D l := raw_edges h.times hu hr
  let c := visitE e D l
  have hc : Timing c (fun u => D u.w) (fun u => T u.w) := h.capture
  have hi : HasEdge c (fun u => D u.w) (fun u => u.item) := Edges.item
  apply (HasSet.filter hb (fun x => Path.Sweep.test (T x) (k x)) (hi.test hc hk.capture)).congr
  intro x
  apply congrArg (pack _)
  ext z
  simp only [l,Path.Sweep.edges,mem_filter,mem_image]

theorem heights (h : HasInput e D) :
    Rationals e (fun x => Path.Sweep.heights (D x).X) :=
  HasSet.insert ((allJobs h).reals (fun x => (D x).X.height) Jobs.item.height) (.const 0)

theorem widths (h : HasInput e D) :
    Rationals e (fun x => Path.Sweep.widths (D x).X) := by
  refine HasSet.insert (HasSet.image (HasSet.pairs (heights h) (heights h)) _ ?_) (.const 0)
  exact h.capacity.capture.sub (HasSet.item.fst.add HasSet.item.snd)

theorem positions (h : HasInput e D) :
    Choices e D (fun x => Path.Sweep.positions (D x).X) :=
  HasSet.image (HasSet.pairs (allJobs h) (heights h)) _ HasSet.item

end Low

end SAP.Runtime
