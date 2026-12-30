/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadGreedy

@[expose] public section

/-! A forward iteration of the greedy rule, including the empty-set branch. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source}
    {L U : ∀ x, (D x).Label → ℚ} {s : ∀ x, Finset (D x).Label}
    {a : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label} {v : Ω → ℚ}

namespace Greedy

variable {ι : Type} [LinearOrder ι]
abbrev State (ι : Type) := Finset ι × Answer ι

def advance (X : Instance ι) (L U : ι → ℚ) (q : State ι) : State ι :=
  if h : q.1.Nonempty then
    let j := largest X q.1 h
    (q.1.erase j, Broad.take X L U q.2 j)
  else q

def stage (X : Instance ι) (L U : ι → ℚ) (q : State ι) : ℕ → State ι
  | 0 => q
  | n+1 => advance X L U (stage X L U q n)

theorem process_eq (X : Instance ι) (L U : ι → ℚ) (q : State ι) (n : ℕ) :
    Broad.process X L U n q.1 q.2 = (stage X L U q n).2 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have step : stage X L U q (n+1) = stage X L U (advance X L U q) n := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (advance X L U) ih
    rw [step,← ih]
    by_cases h : q.1.Nonempty
    · simp only [process,advance,dite_eq_left h]
    simp only [process,advance,dite_eq_right h]
    cases n <;> simp only [process,dite_eq_right h]

def encode (D : Source) (q : State D.Label) := (pack D.key q.1,D.answer q.2)

variable {q : ∀ x, State (D x).Label}

theorem insertJob (h : HasInput e D) (hl : HasTab e D L) (hu : HasTab e D U)
    (ha : HasAnswer e D a) (hi : HasJob e D i) :
    HasAnswer e D (fun x => Broad.take (D x).X (L x) (U x) (a x) (i x)) := by
  have hc := greedyChoices h hl hu ha hi
  apply Runs.split (HasSet.nonempty hc)
  · apply (greedyPlace (h.reindex Subtype.val) (ha.reindex Subtype.val)
      (hi.reindex Subtype.val) (Rationals.minimum (hc.reindex Subtype.val)
        (fun x => x.property))).congr
    intro x
    dsimp only
    rw [Broad.take,dite_eq_left x.property]
  apply (ha.reindex Subtype.val).congr
  intro x
  dsimp only
  rw [Broad.take,dite_eq_right x.property]

theorem next (h : HasInput e D) (hl : HasTab e D L) (hu : HasTab e D U)
    (hq : Runs e (fun x => encode (D x) (q x))) :
    Runs e (fun x => encode (D x) (advance (D x).X (L x) (U x) (q x))) := by
  have hs : Jobs e D (fun x => (q x).1) := hq.fst
  have ha : HasAnswer e D (fun x => (q x).2) := hq.snd
  apply Runs.split (HasSet.nonempty hs)
  · let p : {x // (q x).1.Nonempty} → Ω := Subtype.val
    have hi := Jobs.tallest (hs.reindex p) (fun x => x.property)
    apply ((Jobs.remove (hs.reindex p) hi).pair
      (insertJob (h.reindex p) (hl.reindex p) (hu.reindex p) (ha.reindex p) hi)).congr
    intro x
    dsimp only
    rw [advance,dite_eq_left x.property]
    rfl
  apply (hq.reindex Subtype.val).congr
  intro x
  rw [advance,dite_eq_right x.property]

end Greedy
end SAP.Runtime.Low
