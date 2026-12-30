/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimePickArc
public import SAP.QuantitativeTimePickPool

@[expose] public section

/-! Solving the path dissection, including the bonus for visiting all layers. -/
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
set_option maxHeartbeats 1500000
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}
variable {i j : ∀ x, Pick (D x)}
    {U : ∀ x, Finset (Pick (D x))}
open Split

abbrev stripes {D : Source} {m : ℕ} (T : Schedule D.X m) (U : Finset (Pick D)) :
    Division PickCode where
  I := Pick D
  sep := Path.Arc.separator (arch (D := D) T)
  key := label D
  w i := Path.bonus (prize (D := D) T) U + prize (D := D) T i

theorem Timing.splits (h : Timing e D T) (U : ∀ x, Finset (Pick (D x))) :
    CanSplit e (fun x => stripes (D := D x) (T x) (U x)) := by
  constructor
  · constructor
    intro Γ _ _ p z hz i j hi hj
    exact (sortPicks D e).le p hz (i := i) (j := j) hi.fst hj.fst
  intro Γ _ _ p z hz i j hi hj
  exact HasPick.compare (i := i) (j := j) hi.fst hj.fst (h.pull p hz)

theorem Picks.bonus (hu : Picks e D U) (h : Timing e D T) :
    Runs e (fun x => Path.bonus (prize (D := D x) (T x)) (U x)) := by
  let c := visitP e D U
  have hc : Timing c (fun u => D u.w) (fun u => T u.w) := h.capture
  have hi : HasPick c (fun u => D u.w) (fun u => u.item) := Picks.item
  have hp := hi.pay hc
  refine Runs.add ((Runs.const 2).mul (HasSet.sum hu _ ?_)) (.const 1)
  exact (hp.max hp.neg).congr fun _ => abs_eq_max_neg.symm

theorem Picks.toDivision (hu : Picks e D U) (h : Timing e D T) :
    RegionOf e (fun x => stripes (D := D x) (T x) (U x)) U := by
  let c := visitP e D U
  have hc : Timing c (fun u => D u.w) (fun u => T u.w) := h.capture
  have hi : HasPick c (fun u => D u.w) (fun u => u.item) := Picks.item
  apply (HasSet.image hu (b := fun x => (stripes (D := D x) (T x) (U x)).entry) (fun _ => id)
    (hi.pair ((hu.bonus h).capture.add (hi.pay hc)))).congr
  intro x
  apply congrArg (pack _)
  ext i
  dsimp only
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [← h]
    exact hj
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem Picks.select (hu : Picks e D U) (h : Timing e D T) :
    Picks e D (fun x => Path.select (arch (D := D x) (T x)) (prize (D := D x) (T x)) (U x)) := by
  have hk := (h.splits U).choose (hu.toDivision h)
  apply (HasSet.image hk (b := fun x => label (D x)) (fun _ => id) HasSet.item.fst).congr
  intro x
  apply congrArg (pack _)
  ext i
  dsimp only
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [← h]
    exact hj
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem Timing.routeSearch (h : Timing e D T) (hk : HasTab e D k)
    (hu : Choices e D u) (hr : Rationals e r) :
    Picks e D (fun x => (board (T x) (k x) (u x) (r x)).run) :=
  (h.pool hk hu hr).select h

end Low

end SAP.Runtime
