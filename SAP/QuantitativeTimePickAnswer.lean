/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimePickRead

@[expose] public section

/-! Projecting a list of path choices to two real assignments. -/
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
set_option maxHeartbeats 1500000

theorem Edges.allItems (h : Edges e D V) :
    Choices e D (fun x => Path.Sweep.allItems (V x)) :=
  HasSet.biUnion h _ Edges.item.live

theorem Edges.atName (h : Edges e D V) {a : ∀ x, (D x).Label} (ha : HasJob e D a) :
    Runs e (fun x => Path.Sweep.atName (V x) (a x)) := by
  let c := visitC e D (fun x => Path.Sweep.allItems (V x))
  have hi : HasChoice c (fun u => D u.w) (fun u => u.item) := Choices.item
  have hh := HasSet.filter h.allItems (fun x i => idOf i = a x) (hi.job.eq ha.capture)
  apply Runs.split (HasSet.nonempty hh)
  · apply (Choices.minimum (hh.reindex Subtype.val) (fun y => y.property)).snd.congr
    intro x
    unfold Path.Sweep.atName
    rw [dite_eq_left x.property]
    rfl
  · apply (Runs.const 0).congr
    intro x
    unfold Path.Sweep.atName
    rw [dite_eq_right x.property]

theorem Edges.explicit (h : Edges e D V) (hd : HasInput e D) :
    HasAnswer e D (fun x => Path.Sweep.explicit (V x)) :=
  answer hd (HasSet.image h.allItems _ Choices.item.job) (hd.tab _
    (Edges.atName h.capture HasJobs.item))

theorem Picks.route (h : Picks e D U) :
    Edges e D (fun x => (U x).image Path.step) :=
  HasSet.image h _ Picks.item.edge

theorem Picks.pathAnswer (h : Picks e D U) (hd : HasInput e D)
    (T : ∀ x, Schedule (D x).X (m x)) (k : ∀ x, (D x).Label → Bool)
    (u : ∀ x, Finset (Choice (D x))) (r : Ω → Finset ℚ) :
    HasAnswer e D (fun x => (board (T x) (k x) (u x) (r x)).output (U x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : Picks c (fun u => D u.w) (fun u => U u.w) := h.capture
  exact answer hd h.labels (hd.tab _ (hd.capacity.capture.sub (hc.depth HasJobs.item
    (fun y => T y.w) (fun y => k y.w) (fun y => u y.w) (fun y => r y.w))))

end Low

end SAP.Runtime
