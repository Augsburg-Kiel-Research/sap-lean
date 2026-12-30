/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOneSided

@[expose] public section

/-!
# The concrete trials after the spread reduction

Given the original flush rows and the input labels, compute one answer
covering the alternating-cut score, the leaf score, and the seven
block scores. No list of surviving small tasks, marks or comparison
addresses enters the algorithm.
-/
namespace SAP.Quantitative.Rows
open Finset Cells Shifts

variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (rows : Answer ι) (all s : Finset ι) (q : Mass) (scale : ℝ) (y : ι → ℝ)

/-- Geometric properties of the surviving comparison before deleting
any spine tasks or leaves. -/
structure Survivors : Prop where
  flush : Flush X rows
  disjoint : Disjoint rows.tasks all
  subset : s ⊆ all
  fits : X.Fits s y
  sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j
  nonneg : 0 ≤ scale
  medium : q.M - (1/2^32 + 6*b) ≤ scale*(X.value rows.tasks : ℝ)
  upper : scale*(X.value rows.tasks : ℝ) ≤ 2+E
  kept : q.I + q.J + q.S - deletions ≤ scale*(X.value s : ℝ)
  small : scale*(X.value s : ℝ) ≤ q.I + q.J + q.S
  marked : ∀ i ∈ s, ∃ t ∈ samples X all rows, X.Active i t
  opposite : ∀ i ∈ s, Opposite X rows i
  short : ∀ i ∈ s, (touched X rows i).card ≤ 2^27
  spread : Bands.Spread X rows s

omit [LinearOrder ι] in
theorem profit_sum :
    ∑ i ∈ s, scale*(X.profit i : ℝ) = scale*(X.value s : ℝ) := by
  rw [← mul_sum,Instance.value,Rat.cast_sum]

variable {X rows all s q scale y}

namespace Survivors

variable (h : Survivors X rows all s q scale y)

noncomputable def data : Leaves ι q where
  s := s
  profit i := scale*(X.profit i:ℝ)
  touches i := (touched X rows i).card
  marks := markCount X all rows
  rows := scale*(X.value rows.tasks:ℝ)
  leaves := scale*(X.value (leaves X rows):ℝ)
  nonneg i _ := mul_nonneg h.nonneg (Rat.cast_nonneg.mpr (X.profit_nonneg i))
  count i hi := ⟨(mark_iff X all rows i).mpr (h.marked i hi),mark_bound X all rows i⟩
  medium := h.medium
  kept := by rw [profit_sum]; exact h.kept
  subset := by rw [profit_sum]; exact h.small

theorem realizes :
    let ts := times X all rows
    let p := points X all ts
    Realizes X (withoutLeaves X rows) all (first X ts.length p) p h.data scale y := by
  refine ⟨h.flush.withoutLeaves_flush,h.disjoint.mono_left (fun _ hi => spine_mem hi),
    list_marks X all (times_sorted X all rows),h.subset,h.fits,
    fun i hi j hj => h.sep i hi j (spine_mem hj),h.nonneg,?_,fun _ _ => rfl⟩
  change scale*(X.value rows.tasks : ℝ) - scale*(X.value (leaves X rows):ℝ) ≤ _
  rw [← row_split X rows,Rat.cast_add,mul_add,add_sub_cancel_right]

theorem blocks (j : ℕ) (hj : j ∈ range 7) :
    h.data.blockScore j ≤ scale*(X.value (spineTrial X rows all).tasks:ℝ) :=
  h.realizes.bound (n := 7) le_rfl hj

variable [Fintype ι] {m : ℕ} (T : Schedule X m)

theorem leaf_trial :
    ∃ c : Bool, h.data.leafScore ≤
      scale*(X.value (Bands.recover T rows (withLeaves X rows c)).tasks:ℝ) := by
  obtain ⟨c,hv,hp,hclear⟩ := h.flush.leaf_comparison
  have offer : Bands.Offered X rows (withLeaves X rows c) s :=
    ⟨(h.disjoint.mono_right h.subset).mono_left (retain_sub X rows c),
      fun i _ => hclear i _ (width_slack X rows i)⟩
  have hs := Bands.recover_score T h.nonneg hv h.spread offer
  have hl : (X.value rows.tasks:ℝ) + (X.value (leaves X rows):ℝ) ≤
      2*(X.value (withLeaves X rows c).tasks:ℝ) := by exact_mod_cast hp
  refine ⟨c,?_⟩
  change (scale*(X.value rows.tasks:ℝ) + scale*(X.value (leaves X rows):ℝ))/2 +
    (1-1/2^9)*(∑ i ∈ s, scale*(X.profit i:ℝ)) ≤ _
  rw [profit_sum]
  have hm := mul_le_mul_of_nonneg_left hl h.nonneg
  linarith only [hm,hs]

theorem shift_trial :
    ∃ p ∈ range (2*(2^27)), h.data.shiftScore ≤
      scale*(X.value (Bands.recover T rows (Phase.trial X rows (2^27) p)).tasks:ℝ) := by
  obtain ⟨p,hp,hs⟩ := Phase.shift_score (t := h.data) scale h.flush rfl h.upper
    h.opposite (fun _ _ => rfl) h.short
  let a := Phase.trial X rows (2^27) p
  let u := Phase.clearSet X rows s (2^27) p
  have hu : u ⊆ s := filter_subset _ _
  have offer : Bands.Offered X rows a u :=
    ⟨(h.disjoint.mono_right (hu.trans h.subset)).mono_left (filter_subset _ _),
      fun _ hi => (mem_filter.mp hi).2⟩
  have hv : X.Valid a := Phase.valid h.flush (by positivity) _
  have hl := Bands.recover_score T h.nonneg hv (h.spread.restrict hu) offer
  refine ⟨p,hp,hs.trans ?_⟩
  change scale*(X.value a.tasks:ℝ) + (99/100)*(∑ i ∈ u, scale*(X.profit i:ℝ)) ≤ _
  rw [profit_sum]
  have hn := mul_nonneg h.nonneg (Rat.cast_nonneg (K := ℝ) |>.mpr (X.value_nonneg u))
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (99:ℝ)/100 ≤ 1-1/2^9) hn) _) hl

end Survivors
end SAP.Quantitative.Rows
