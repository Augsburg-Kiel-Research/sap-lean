/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEdges
public import SAP.QuantitativeTimePairLex
public import SAP.QuantitativeTimeDivisionTable

@[expose] public section

/-! Tie breaking on sweep edges and optional task names. -/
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

abbrev Pick (D : Source) := Path.Choice (Edge D.Label) D.Label
abbrev PickCode := EdgeCode × List Job
def label (D : Source) : Pick D ↪ PickCode := lexCode (vector D) (singletonKey D.key)

abbrev HasPick (e : Ω → R) (D : Ω → Source) (i : ∀ x, Pick (D x)) :=
  Runs e (fun x => label (D x) (i x))
abbrev Picks (e : Ω → R) (D : Ω → Source) (U : ∀ x, Finset (Pick (D x))) :=
  HasSet e (fun x => label (D x)) U
abbrev visitP (e : Ω → R) (D : Ω → Source) (U : ∀ x, Finset (Pick (D x))) :=
  setRead U e (fun x => label (D x))

variable {i j : ∀ x, Pick (D x)} {U : ∀ x, Finset (Pick (D x))}

theorem Picks.item : HasPick (visitP e D U) (fun u => D u.w) (fun u => u.item) := HasSet.item

theorem HasPick.edge (h : HasPick e D i) :
    HasEdge e D (fun x => Path.step (i x)) := h.fst

theorem HasPick.name (h : HasPick e D i) :
    HasMaybe e (fun x => (D x).job) (fun x => Path.name (i x)) := h.snd

theorem sortMarks (D : Ω → Source) (e : Ω → R) : Sorts e (fun x => mark (D x)) := by
  constructor
  intro Γ B _ p z hz i j hi hj
  exact HasChoice.le hi hj

theorem sortEdges (D : Ω → Source) (e : Ω → R) : Sorts e (fun x => vector (D x)) :=
  (Sorts.nat e).lex ((Sorts.rat e).lex (sortMarks D e).lexList)

def optKey (D : Source) : WithBot D.Label ↪ List Job := singletonKey D.key

private def optIndex (D : Source) (i : Option D.Label) := i.elim 0 (fun j => D.index j + 1)

private theorem sort_opt (D : Source) (i j : WithBot D.Label) :
    optIndex D i ≤ optIndex D j ↔ i ≤ j := by
  induction i using WithBot.recBotCoe with
  | bot => exact iff_of_true (Nat.zero_le _) bot_le
  | coe i =>
    induction j using WithBot.recBotCoe with
    | bot => exact iff_of_false (Nat.not_succ_le_zero _) (not_le_of_gt (WithBot.bot_lt_coe i))
    | coe j =>
      rw [WithBot.coe_le_coe]
      exact Nat.succ_le_succ_iff

theorem sortOpt (D : Ω → Source) (e : Ω → R) :
    Sorts e (fun x => optKey (D x)) := by
  constructor
  intro Γ B _ p z hz i j hi hj
  have aux {a : ∀ y, WithBot (D (p y)).Label} (h : Runs z (fun y => optKey (D (p y)) (a y))) :
      Runs z (fun y => optIndex (D (p y)) (a y)) :=
    HasMaybe.elim (a := fun y => (D (p y)).job) (q := fun y => a y) h (.const 0) _
      (HasJobs.item.index.plus (.const 1))
  apply ((aux hi).leN (aux hj)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact sort_opt _ _ _

theorem sortPicks (D : Ω → Source) (e : Ω → R) : Sorts e (fun x => label (D x)) :=
  Sorts.lex (J := fun x => WithBot (D x).Label) (sortEdges D e) (sortOpt D e)

end Low

end SAP.Runtime
