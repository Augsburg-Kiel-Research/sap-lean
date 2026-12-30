/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeBlock

@[expose] public section

/-!
# A signed height scan for one time side

The common address fixes one inequality of the window test.
The other inequality is read from the time tape, reversing height
order exactly when increasing the coordinate loses eligibility.
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows
open scoped Time
variable {ι : Type}

structure Channel (ι : Type) where
  p : ℚ
  q : ℚ
  d : Zone
  anchor : ℚ
  extreme : ι

namespace Channel
variable (C : Channel ι) (X : Instance ι)

def origin := C.d.origin C.p C.q
def coord := Zone.coord C.p C.q C.d
def extent := Zone.extent X C.p C.q C.d

def upperTest : Bool :=
  match C.d with
  | .left => false
  | .right => true
  | .middleUp | .middleDown => decide (C.anchor = C.p)

def reversed := decide (C.upperTest = C.d.forward)
def signed (z : ℚ) := if C.reversed then -z else z

def limit (e : Tile ι) :=
  if C.upperTest then C.origin - Time.hi X e else Time.lo X e - C.origin

structure Correct : Prop where
  lo : 0 ≤ C.p
  order : C.p ≤ C.q
  hi : C.q ≤ X.capacity
  edge : C.anchor = C.p ∨ C.anchor = C.q

variable {C X} {z : ℚ} {e : Tile ι}

theorem anchor_side (h : C.Correct X) (hl : 0 ≤ z) (hr : z ≤ C.extent X) :
    if C.upperTest then C.anchor ≤ C.coord z else C.coord z ≤ C.anchor := by
  obtain ⟨_,ho,_,he⟩ := h
  rcases C with ⟨p,q,d,a,i⟩
  cases d <;> simp only [upperTest,coord,Zone.coord,Zone.forward,Zone.origin,
    extent,Zone.extent,Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq] at ho he hr ⊢
  · rcases he with h|h <;> linarith only [h,hl,ho]
  · split
    next ha => linarith only [ha,hl]
    next ha => linarith only [he.resolve_left ha,hr]
  · split
    next ha => linarith only [ha,hr]
    next ha => linarith only [he.resolve_left ha,hl]
  · rcases he with h|h <;> linarith only [h,hl,ho]

theorem coord_range (h : C.Correct X) (hl : 0 ≤ z) (hr : z ≤ C.extent X) :
    0 ≤ C.coord z ∧ C.coord z ≤ X.capacity := by
  obtain ⟨hp,ho,hq,_⟩ := h
  rcases C with ⟨p,q,d,a,i⟩
  cases d <;> simp only [coord,Zone.coord,Zone.forward,Zone.origin,extent,Zone.extent,
    Bool.false_eq_true,ite_true,ite_false] at hp ho hq hr ⊢ <;>
      constructor <;> linarith only [hp,ho,hq,hl,hr]

theorem check (h : C.Correct X) (hl : 0 ≤ z) (hr : z ≤ C.extent X)
    (he : Time.openAt X C.anchor e) :
    C.limit X e ≤ C.signed z ↔ Time.openAt X (C.coord z) e := by
  have ha := anchor_side h hl hr
  unfold limit signed reversed coord origin Time.openAt Zone.coord
  by_cases hu : C.upperTest <;> by_cases hf : C.d.forward <;>
    simp only [hu,hf,coord,Zone.coord,decide_eq_true_eq,Bool.false_eq_true,Bool.true_eq_false,
      ite_true,ite_false] at ha ⊢
  all_goals
    constructor
    · intro hz
      constructor <;> linarith only [hz,ha,he.1,he.2]
    · intro hz
      linarith only [hz.1,hz.2]

variable [LinearOrder ι] [Fintype ι] (C X)
def list (all : Finset ι) :=
  (Time.edges X all).filter fun e => decide (Time.meets X C.extreme e → Time.openAt X C.anchor e)

def tape (all : Finset ι) (M : Map (Tile ι) (Time.State ι)) (b : Time.State ι)
    (e : Option (Tile ι)) :=
  M.tape (C.list X all) (C.limit X) (pay X) (ends X).card b e

def survey (T : Tape (Tile ι)) := if C.reversed then T.survey.reverse else T.survey

end Channel
end SAP.Quantitative.Trim
