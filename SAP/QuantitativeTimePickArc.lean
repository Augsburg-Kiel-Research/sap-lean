/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimePick

@[expose] public section

/-! Computing both separator relations for a pair of route choices. -/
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
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}
variable {i j : ∀ x, Pick (D x)}
    {U : ∀ x, Finset (Pick (D x))}

abbrev arch {D : Source} {m : ℕ} (T : Schedule D.X m) :=
  (board T (fun _ => false) ∅ ∅).arc
abbrev prize {D : Source} {m : ℕ} (T : Schedule D.X m) :=
  (board T (fun _ => false) ∅ ∅).pay

theorem HasPick.first (h : HasPick e D i) (ht : Timing e D T) :
    Runs e (fun x => (arch (D := D x) (T x) (i x)).first) := by
  let c := read (fun x => (Path.name (i x)).toList) e (fun x => (D x).job)
  have hc : Timing c (fun u => D u.w) (fun u => T u.w) := ht.capture
  have hh := h.name.elim h.edge.time (fun x => (T x).first) (hc.first.apply HasJobs.item)
  apply ((h.edge.time.leN hh).branch h.edge.time hh).congr
  intro x
  exact (min_def _ _).symm

theorem HasPick.last (h : HasPick e D i) (ht : Timing e D T) :
    Runs e (fun x => (arch (D := D x) (T x) (i x)).last) := by
  let c := read (fun x => (Path.name (i x)).toList) e (fun x => (D x).job)
  have hc : Timing c (fun u => D u.w) (fun u => T u.w) := ht.capture
  have hh := h.name.elim h.edge.time (fun x => (T x).last) (hc.last.apply HasJobs.item)
  apply ((h.edge.time.leN hh).branch hh h.edge.time).congr
  intro x
  exact (max_def _ _).symm

theorem HasPick.top (h : HasPick e D i) (T : ∀ x, Schedule (D x).X (m x)) :
    Runs e (fun x => (arch (D := D x) (T x) (i x)).top) :=
  h.edge.level.sub (h.name.elim (.const 0) _ HasJobs.item.height)

theorem HasPick.pay (h : HasPick e D i) (ht : Timing e D T) :
    Runs e (fun x => prize (D := D x) (T x) (i x)) :=
  (h.edge.reward ht).add (h.name.elim (.const 0) _ HasJobs.item.profit)

theorem HasPick.compare (hi : HasPick e D i) (hj : HasPick e D j) (ht : Timing e D T) :
    Runs e (fun x => decide ((arch (D := D x) (T x) (i x)).Before
      (arch (D := D x) (T x) (j x)))) ∧
    Runs e (fun x => decide ((arch (D := D x) (T x) (i x)).After
      (arch (D := D x) (T x) (j x)))) := by
  have ha := hi.top T
  have hb := hj.top T
  have hc := (ha.lt hb).conj (hi.edge.level.le hb)
  unfold Path.Arc.Before Path.Arc.After
  exact ⟨((hj.last ht).ltN hi.edge.time).conj ((ha.le hb).conj
      (((hi.first ht).leN (hj.last ht)).imp hc |>.conj
        (((hj.edge.time.plus (.const 1)).equal hi.edge.time).imp
          (HasSet.eq (hj.edge.dst ht) (hi.edge.src ht))))),
    (hi.edge.time.ltN (hj.first ht)).conj ((ha.le hb).conj
      (((hj.first ht).leN (hi.last ht)).imp hc |>.conj
        (((hi.edge.time.plus (.const 1)).equal hj.edge.time).imp
          (HasSet.eq (hi.edge.dst ht) (hj.edge.src ht)))))⟩

end Low

end SAP.Runtime
