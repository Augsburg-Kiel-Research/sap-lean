/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Scale
public import DSA.Bounds
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Uniform storage allocation. Labels distinguish tasks even if all their data coincide.
A task occupies the same half-open address interval for its entire lifetime. -/
namespace SAP

structure Instance (ι : Type) extends DSA.Instance ι where
  capacity : ℚ
  cap_pos : 0 < capacity
  profit : ι → ℚ
  profit_nonneg : ∀ i, 0 ≤ profit i

namespace Instance
variable {ι : Type} (X : Instance ι)

/-- Profit of the selected tasks. -/
def value (s : Finset ι) : ℚ := ∑ i ∈ s, X.profit i

/-- Only selected labels impose constraints. No rounding of comparison addresses. -/
structure Fits (s : Finset ι) (y : ι → ℝ) : Prop where
  bottom : ∀ i ∈ s, 0 ≤ y i
  top : ∀ i ∈ s, y i + X.height i ≤ X.capacity
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j →
    y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i

def Feasible (s : Finset ι) : Prop := ∃ y, X.Fits s y

def Approx (r : ℚ) (s : Finset ι) (y : ι → ℚ) : Prop :=
  X.Fits s (fun i => (y i : ℝ)) ∧ ∀ t, X.Feasible t → X.value t ≤ r * X.value s

/-- The subproblem in which the choice of labels is already made. -/
def selected (s : Finset ι) : DSA.Instance s :=
  ⟨fun i => X.start i, fun i => X.stop i, fun i => X.height i,
    fun i => X.valid i, fun i => X.pos i⟩

theorem value_nonneg (s : Finset ι) : 0 ≤ X.value s :=
  Finset.sum_nonneg fun i _ => X.profit_nonneg i

theorem value_mono {s t : Finset ι} (h : s ⊆ t) : X.value s ≤ X.value t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => X.profit_nonneg i

theorem empty : X.Fits ∅ (fun _ => 0) := by constructor <;> simp

variable {X} {s t : Finset ι} {y : ι → ℝ}

theorem Fits.restrict (h : X.Fits s y) (ht : t ⊆ s) : X.Fits t y :=
  ⟨fun i hi => h.bottom i (ht hi), fun i hi => h.top i (ht hi),
    fun i hi j hj => h.sep i (ht hi) j (ht hj)⟩

theorem Fits.dsa (h : X.Fits s y) :
    (X.selected s).Fits (fun i => y i) X.capacity :=
  ⟨Rat.cast_nonneg.mpr X.cap_pos.le, fun i => h.bottom i i.property,
    fun i => h.top i i.property, fun i j ne =>
      h.sep i i.property j j.property (fun e => ne (Subtype.ext e))⟩

theorem Fits.of_dsa (h : (X.selected s).Fits (fun i => y i) X.capacity) :
    X.Fits s y :=
  ⟨fun i hi => h.bottom ⟨i,hi⟩, fun i hi => h.top ⟨i,hi⟩,
    fun i hi j hj ne => h.sep ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ne (congrArg Subtype.val e))⟩

theorem Fits.peak (h : X.Fits s y) : (X.selected s).peak ≤ X.capacity :=
  Rat.cast_le (K := ℝ) |>.mp h.dsa.peak_le

theorem Fits.height (h : X.Fits s y) (i : ι) (hi : i ∈ s) :
    X.height i ≤ X.capacity :=
  Rat.cast_le (K := ℝ) |>.mp (h.dsa.height_le ⟨i,hi⟩)

theorem Fits.pair (h : X.Fits s y) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) (hm : X.Meet i j) : X.height i + X.height j ≤ X.capacity := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add]
  rcases h.sep i hi j hj ne hm with e | e
  · linarith [h.bottom i hi, h.top j hj]
  · linarith [h.bottom j hj, h.top i hi]

theorem Fits.integral (h : X.Fits s y) {d : ι → ℕ}
    (hd : ∀ i ∈ s, X.height i = d i) :
    X.Fits s (fun i => (⌊y i⌋₊ : ℝ)) := by
  have hh : (X.selected s).Integral (fun i => d i) := fun i => hd i i.property
  exact Fits.of_dsa (hh.floor_fits h.dsa)

end Instance
end SAP
