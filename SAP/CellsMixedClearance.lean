/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedMin
public import SAP.GapMarks

@[expose] public section

/-!
# Original clearances and controller minima

The order of the two comparison rows forces the original clearance
of a medium rectangle below its lifetime slack. A simultaneous task in
the outer band uses only this clearance on the corresponding edge.
-/
namespace SAP.Mixed
open Finset Quantitative.Cutoff
open Tiny (inward inward_fits)
open Quantitative.Rows (width slack live width_attained)

variable {ι : Type} (X : Instance ι) (k : ℕ) (s : Finset ι) {y : ι → ℝ}
    (hy : X.Fits s y) {D : ι → Bool} (hd : Position.Sides (classes X k s) y D)
    {i j : ι}

include hy in
theorem ordered {l : ι} (hj : j ∈ (pushed X k s y).tasks)
    (hl : l ∈ (pushed X k s y).tasks) (hne : j ≠ l) (hm : X.Meet j l) :
    inward X y (side (pushed X k s y) j) j + X.height j + X.height l ≤ X.capacity := by
  have hr := row_near X k s y hy
  have hh : X.capacity - X.height j ≠ 0 := by
    linarith only [X.pos l,hr.fits.pair hj hl hne hm]
  rcases hr.fits.sep j hj l hl hne hm with h|h
  · have hs : side (pushed X k s y) j = false := by
      simp [side,pushed,Quantitative.Rows.push,(hr.opposite hj hl h).1]
    rw [hs]
    change y j + _ + _ ≤ _
    linarith only [h,hr.fits.top l hl]
  · have hs : side (pushed X k s y) j = true := by
      simp [side,pushed,Quantitative.Rows.push,(hr.opposite hl hj h).2,hh]
    rw [hs]
    change (X.capacity:ℝ) - y j - X.height j + _ + _ ≤ _
    linarith only [h,hr.fits.bottom l hl]

include hy in
theorem clearance [LinearOrder ι] (hj : j ∈ (pushed X k s y).tasks) :
    inward X y (side (pushed X k s y) j) j ≤ width X (pushed X k s y) j := by
  let rows := pushed X k s y
  obtain ⟨t,ha,he⟩ := width_attained X rows j
  change _ ≤ (width X rows j:ℝ)
  rw [← he]
  by_cases hn : ∃ l ∈ live X rows t, j ≠ l
  · obtain ⟨l,hl,hne⟩ := hn
    obtain ⟨hl,hh⟩ := mem_filter.mp hl
    rw [(row_flush X k s y hy).pair_slack hj hl hne ha hh,Rat.cast_sub,Rat.cast_add]
    linarith only [ordered X k s hy hj hl hne (X.meet_of_active ha hh)]
  · have heq : live X rows t = {j} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨hj,ha⟩,fun l hl => (of_not_not fun h => hn ⟨l,hl,h⟩).symm⟩
    rw [slack,heq,sum_singleton,Rat.cast_sub]
    exact le_sub_iff_add_le.mpr ((inward_fits hy _).top _ (row_mem X k s y hj).1)

include hy hd in
theorem controller (hi : i ∈ (classes X k s).near) (hj : j ∈ (pushed X k s y).tasks)
    (hm : X.Meet i j) :
    inward X y (D i) i + X.height i ≤ inward X y (D i) j := by
  let P := classes X k s
  have hs : i ∈ s := Position.sub_near P hi
  have hu : inward X y (D i) i + X.height i ≤ (P.r:ℝ) :=
    (hd.range _ hi).trans (Rat.cast_le.mpr (Classes.room_bounds (P := P) hy hi).2)
  have hl : (P.r:ℝ) < X.height j := Rat.cast_lt.mpr
    (((residual_bounds X k s).1.trans_lt (residual_bounds X k s).2.1).trans_le
      (row_mem X k s y hj).2)
  have hj' := (row_mem X k s y hj).1
  have hf := inward_fits hy (D i)
  have hn : i ≠ j := by
    rintro rfl
    linarith only [hl,hu,hf.bottom i hs]
  rcases hf.sep i hs j hj' hn hm with h|h
  · exact h
  · linarith only [hu,hl,h,hf.bottom j hj',X.height_pos i]

include hy hd in
theorem edge_clearance [LinearOrder ι] (hi : i ∈ (classes X k s).near) :
    inward X y (D i) i + X.height i ≤ edgeMin (classes X k s) (pushed X k s y) (D i) i := by
  let P := classes X k s
  rcases attained P (pushed X k s y) (D i) i with h|⟨j,hj,hm,hs,h⟩
  · rw [h]; exact hd.range _ hi
  · rw [h,minimum,Rat.cast_min]
    apply le_min
    · exact (hd.range _ hi).trans (Rat.cast_le.mpr (Classes.room_bounds (P := P) hy hi).2)
    · have hh := clearance X k s hy hj
      rw [hs] at hh
      exact (controller X k s hy hd hi hj hm).trans hh

end SAP.Mixed
