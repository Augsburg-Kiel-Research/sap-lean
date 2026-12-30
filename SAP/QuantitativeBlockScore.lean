/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeMarks
public import SAP.QuantitativeTrials

@[expose] public section

/-!
# The block-score obligation for a fixed choice of surviving rows

Only the common-cut tasks and the fixed row packing enter this module.
A search that includes or dominates this trial therefore covers all
seven block scores simultaneously.
-/
namespace SAP.Quantitative.Rows

open Finset Windows Shifts

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {rows : Answer ι}
  {all : Finset ι} {start : ι → ℕ} {points : ℕ → ℚ}
  {q : Mass} {t : Leaves ι q} {scale : ℝ} {y : ι → ℝ} {n : ℕ}

/-- The interface to a concrete packing of the surviving medium tasks.
The subset `t.s` is used only for the comparison. -/
structure Realizes (X : Instance ι) (rows : Answer ι) (all : Finset ι)
    (start : ι → ℕ) (points : ℕ → ℚ) (t : Leaves ι q) (scale : ℝ) (y : ι → ℝ) : Prop where
  flush : Flush X rows
  disjoint : Disjoint rows.tasks all
  marked : Marked X all start t.marks points
  subset : t.s ⊆ all
  fits : X.Fits t.s y
  sep : ∀ i ∈ t.s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j
  nonneg : 0 ≤ scale
  gain : t.rows - t.leaves ≤ scale*(X.value rows.tasks : ℝ)
  profit : ∀ i ∈ t.s, t.profit i = scale*(X.profit i : ℝ)

namespace Realizes

variable (g : Realizes X rows all start points t scale y)
include g

theorem valid (n : ℕ) : X.Valid (trial n X rows all start t.marks) :=
  (trial_valid g.flush.valid g.disjoint g.marked n).1

omit [LinearOrder ι] in
theorem scaling (j : ℕ) :
    assigned t.s t.profit t.marks j =
      scale * assigned t.s (fun i => (X.profit i:ℝ)) t.marks j := by
  unfold assigned
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [g.profit i hi,mul_assoc]

theorem bound (hn : 7 ≤ n) {j : ℕ} (hj : j ∈ range 7) :
    t.blockScore j ≤ scale*(X.value (trial n X rows all start t.marks).tasks:ℝ) := by
  have limits' : ∀ i ∈ all, 0 ≤ lower X rows i ∧ upper X rows i ≤ X.capacity :=
    fun i _ => limits X rows i
  have hu := shifts_bound limits' g.marked
    (comparison_windows g.flush g.disjoint g.subset g.fits g.sep) g.subset j
  have hb : (X.value (shifts X (lower X rows) (upper X rows) all start t.marks j).tasks:ℝ) ≤
      (X.value (byScales n X (lower X rows) (upper X rows) all start t.marks).tasks:ℝ) :=
    Rat.cast_le.mpr (X.le_best (List.mem_map.mpr
      ⟨j,List.mem_range.mpr ((mem_range.mp hj).trans_le hn),rfl⟩))
  have hl := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hb
    (show (0:ℝ) ≤ 4 by norm_num))) g.nonneg
  rw [(trial_valid g.flush.valid g.disjoint g.marked n).2,Rat.cast_add,
    Leaves.blockScore,g.scaling]
  linarith only [g.gain,hl]

theorem covers {comparison : Finset ι} {answers : List (Answer ι)}
    (hn : 7 ≤ n) (norm : scale*(X.value comparison : ℝ) = 3)
    (dominates : ∃ a ∈ answers,
      X.value (trial n X rows all start t.marks).tasks ≤ X.value a.tasks) :
    ∀ j ∈ range 7, Covers X comparison answers (t.blockScore j) := by
  intro j hj
  obtain ⟨a,ha,hle⟩ := dominates
  refine ⟨a,ha,?_⟩
  have he : t.blockScore j - 2^16*f ≤ scale*(X.value a.tasks:ℝ) :=
    (sub_le_self _ (by unfold f; positivity : (0:ℝ) ≤ 2^16*f)).trans
      ((g.bound hn hj).trans (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hle) g.nonneg))
  have hs := mul_le_mul_of_nonneg_right he
    (Rat.cast_nonneg.mpr (X.value_nonneg comparison) : (0:ℝ) ≤ X.value comparison)
  rwa [mul_right_comm scale, norm] at hs

end Realizes

theorem covers_from_marks {comparison : Finset ι} {answers : List (Answer ι)}
    {times : List ℚ}
    (g : Realizes X rows all (first X times.length (Shifts.points X all times))
      (Shifts.points X all times) t scale y)
    (hm : t.marks = countMarks X times.length (Shifts.points X all times))
    (norm : scale*(X.value comparison : ℝ) = 3)
    (dominates : ∃ a ∈ answers,
      X.value (solve X rows all times).tasks ≤ X.value a.tasks) :
    ∀ j ∈ range 7, Covers X comparison answers (t.blockScore j) := by
  apply g.covers (n := 7) le_rfl norm
  rw [hm]
  exact dominates

end SAP.Quantitative.Rows
