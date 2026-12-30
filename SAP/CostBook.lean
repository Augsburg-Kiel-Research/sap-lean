/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostElect

@[expose] public section

/-! A finite description of the cell game. The witness update is recorded
separately, since a backward step needs no part of the accepted path. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}

structure Book (S J H : Type) where
  σ : Type
  β : Type
  α : Type
  [ds : DecidableEq σ]
  [db : DecidableEq β]
  [fb : Fintype β]
  key : σ ↪ S
  ref : β ↪ J
  payload : Action σ β α → H
  states : List σ
  cover : ∀ s, s ∈ states
  coords : List β
  once : coords.Nodup
  every : ∀ j, j ∈ coords
  η : ℚ
  cost : ℚ
  terminal : σ → ℚ
  stages : List (Stage σ β α)
  valid : ∀ m ∈ stages, ∀ s, ∀ a ∈ leaves (m s), 0 ≤ a.z

attribute [instance] Book.ds Book.db Book.fb

abbrev Line (S : Type) := List (S × ℚ)
abbrev Card (S J H : Type) := (ℚ × ℚ × ℚ) × (S × S) × (Line J × Line J) × H
abbrev Frame (S J H : Type) := List (S × List (Card S J H))

namespace Book
variable (P : Book S J H)

abbrev Choice := Action P.σ P.β P.α
abbrev Move := Menu P.σ P.β P.α
abbrev Round := Stage P.σ P.β P.α

def line (r : Planner.Row P.σ) : Line S := r.map fun t => (P.key t.1,t.2)

def mult (a : P.Choice) (d : Bool) (j : P.β) :=
  if j ∈ a.active then Coin.factor P.η a.z d else 1

def vector (a : P.Choice) (d : Bool) : Line J :=
  P.coords.map fun j => (P.ref j,P.mult a d j)

def card (a : P.Choice) : Card S J H :=
  ((a.reward,Coin.prob a.z true,Coin.prob a.z false),
    (P.key (a.next true),P.key (a.next false)),(P.vector a true,P.vector a false), P.payload a)

def menu (m : P.Move) := (leaves m).map P.card

def frame (m : P.Round) : Frame S J H := P.states.map fun s => (P.key s,P.menu (m s))

def start := P.line (tabulate P.states P.terminal)

def frames := P.stages.map P.frame

def keys := P.states.map P.key

def table (l : List P.Round) := (build P.terminal P.states l).map P.line

end Book

theorem get_value {I B : Type} [DecidableEq S] (k : I ↪ S) (l : List I) (f : I → B)
    {i : I} (hi : i ∈ l) :
    (l.map fun j => (k j,f j)).lookup (k i) = some (f i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : i = j
    · simp [h]
    · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr (k.injective.ne h),
        beq_eq_false_iff_ne.mpr (k.injective.ne (Ne.symm h))] using
        ih ((List.mem_cons.mp hi).resolve_left h)

theorem Book.read_line [DecidableEq S] (P : Book S J H) (r : Planner.Row P.σ) (s : P.σ) :
    ((P.line r).lookup (P.key s)).getD 0 = Planner.read r s := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨i,q⟩
    by_cases he : s = i
    · simp [line,Planner.read,he]
    simpa [line,Planner.read,List.lookup_cons,beq_eq_false_iff_ne.mpr he,
      beq_eq_false_iff_ne.mpr (Ne.symm he),beq_eq_false_iff_ne.mpr (P.key.injective.ne he),
      beq_eq_false_iff_ne.mpr (P.key.injective.ne (Ne.symm he))] using ih

end SAP.Runtime.Policy
