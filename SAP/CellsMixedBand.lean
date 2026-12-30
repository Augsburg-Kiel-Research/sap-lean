/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsLevelsTable
public import SAP.CellsTiny
public import SAP.CellsMixedWitness

@[expose] public section

/-!
# The threshold between successive mixed palettes

The first omitted dyadic scale defines the lifetime witness test. A
higher cell always ends strictly beyond it. Every controller from a
higher scalar group admits all current cells and cannot witness a test.
-/
namespace SAP.Mixed
open Finset Tiny
open Quantitative.Cutoff (e n)

def threshold (a : ℕ) (g : ℤ) := pow2 (first a (g+1)-306)
def High (a : ℕ) (g : ℤ) (x : ℚ) := 0 < x ∧ g < group a (level x)

variable {a : ℕ} {g h : ℤ} {r x : ℚ} {p : Place}

theorem under_threshold (ha : a ∈ range n) (hx : 0 < x)
    (hk : omitted (level x) ≠ a) : x < threshold a (group a (level x)) := by
  apply lt_of_lt_of_le (bracket hx).2
  rw [← succ]
  exact mono.monotone (show level x + 1 ≤ first a (group a (level x)+1)-306 by
    have := retained ha hk
    omega)

theorem higher_cell (hgh : g < h) (hp : p ∈ palette r a h) :
    threshold a g < trial.right p.2 := by
  have hb := (mem_Ico.mp (member.mp hp).1).1
  have hm := first_mono a (show g+1 ≤ h by omega)
  have he : 2*threshold a g ≤ pow2 p.2.1 := by
    rw [threshold,← succ]
    exact mono.monotone (by omega)
  have hl := (trial.band p.2).1
  unfold Grid.right
  linarith only [he,hl,trial.width_pos p.2.1,positive p.2.1,
    mul_le_mul_of_nonneg_right trial.small (positive p.2.1).le]

theorem High.threshold_le (hh : High a g x) : threshold a g ≤ x := by
  have hf := first_mono a (show g+1 ≤ group a (level x) from hh.2)
  have hb := (bounds a (level x)).1
  exact (mono.monotone (show first a (g+1)-306 ≤ level x by omega)).trans (bracket hh.1).1

theorem High.of_le {y : ℚ} (hh : High a g x) (h : x ≤ y) : High a g y :=
  ⟨hh.1.trans_le h,hh.2.trans_le (group_mono a (order hh.1 h))⟩

theorem High.available {u : ℚ} (hh : High a g x) (hp : p ∈ palette r a g)
    (hu : e*x/2 ≤ u) : trial.right p.2 ≤ u :=
  (offered_above hp hh.1 hh.2).trans hu

def direction (i : Fin 2) := decide (i.val = 1)
def bit (edge : Bool) : Fin 2 := if edge then 1 else 0

theorem bit_direction (edge : Bool) : direction (bit edge) = edge := by cases edge <;> rfl

end SAP.Mixed
