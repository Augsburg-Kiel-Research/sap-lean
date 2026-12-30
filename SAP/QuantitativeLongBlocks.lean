/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRunScore

@[expose] public section

/-!
# A direct fixed-row comparison with twenty-nine scales

With the two rows supplied, the number of row tasks in a block does
not matter. Keep all leaves and use 29 scales of common-cut trials on
the actual row windows. Every task meeting at most 2²⁷ spine tasks and
crossing a mark contributes at least half its weight across the scales.
-/
namespace SAP.Quantitative.Windows
open Finset Shifts

variable {ι : Type} {X : Instance ι} {all s : Finset ι}
    {release deadline y : ι → ℚ} {marks start : ι → ℕ} {points : ℕ → ℚ}

theorem bounded_hit (hw : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2^28) (X : Instance ι) :
    (X.value s:ℝ)/2 ≤ ∑ j ∈ range 29, assigned s (fun i => (X.profit i:ℝ)) marks j := by
  unfold assigned
  rw [cast_profit,div_eq_mul_inv,sum_mul,sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum,hit_sum 29 (by exact_mod_cast (hw i hi).1)]
  apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr (X.profit_nonneg i))
  have hu : (marks i:ℝ) ≤ 2^28 := by exact_mod_cast (hw i hi).2
  linarith only [hu,min_le_right (1:ℝ) ((marks i:ℝ)/2^29)]

variable [LinearOrder ι]

theorem bounded_scales {n : ℕ} (hn : 29 ≤ n)
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) {y : ι → ℝ}
    (hy : InWindows X release deadline s y) (hs : s ⊆ all)
    (hm : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2^28) :
    (X.value s:ℝ)/232 ≤
      (X.value (byScales n X release deadline all start marks).tasks:ℝ) := by
  let V : ℝ := X.value (byScales n X release deadline all start marks).tasks
  have hh : (X.value s:ℝ)/2 ≤ ∑ _j ∈ range 29, 4*V := by
    refine (bounded_hit hm X).trans (sum_le_sum ?_)
    intro j hj
    have hb : (X.value (shifts X release deadline all start marks j).tasks:ℝ) ≤ V :=
      Rat.cast_le.mpr (X.le_best (List.mem_map.mpr
        ⟨j,List.mem_range.mpr ((mem_range.mp hj).trans_le hn),rfl⟩))
    exact (shifts_bound limits h hy hs j).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  change _ ≤ V
  norm_num at hh
  linarith only [hh]

end SAP.Quantitative.Windows

namespace SAP.Quantitative.Rows
open Finset Shifts Windows

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {rows : Answer ι} {all s u : Finset ι} {y : ι → ℝ}

def fullTrial (n : ℕ) (X : Instance ι) (rows : Answer ι) (all : Finset ι) :=
  let ts := times X all rows
  let p := points X all ts
  trial n X rows all (first X ts.length p) (markCount X all rows)

theorem fullTrial_valid (n : ℕ) (hr : Flush X rows) (hd : Disjoint rows.tasks all) :
    X.Valid (fullTrial n X rows all) :=
  (trial_valid hr.valid hd (list_marks X all (times_sorted X all rows)) n).1

theorem fullTrial_bound {n : ℕ} (hn : 29 ≤ n) (hr : Flush X rows) (hd : Disjoint rows.tasks all)
    (hs : s ⊆ all) (hu : Bounded X rows all s u)
    (hy : X.Fits s y)
    (sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j) :
    (X.value rows.tasks:ℝ) + (X.value u:ℝ)/232 ≤
      (X.value (fullTrial n X rows all).tasks:ℝ) := by
  have hm : ∀ i ∈ u, 1 ≤ markCount X all rows i ∧ markCount X all rows i ≤ 2^28 := by
    intro i hi
    refine ⟨(mark_iff X all rows i).mpr (hu.marked i hi),?_⟩
    exact (mark_bound X all rows i).trans (Nat.mul_le_mul_left 2 (hu.short i hi))
  have hw := comparison_windows hr hd hs hy sep
  have hw' : InWindows X (lower X rows) (upper X rows) u y :=
    ⟨hy.restrict hu.subset,fun i hi => hw.range i (hu.subset hi)⟩
  have he := list_marks X all (times_sorted X all rows)
  have hc := bounded_scales hn (fun i _ => limits X rows i) he hw' (hu.subset.trans hs) hm
  unfold fullTrial markCount
  rw [(trial_valid hr.valid hd he n).2,Rat.cast_add]
  exact add_le_add_right hc _

end SAP.Quantitative.Rows
