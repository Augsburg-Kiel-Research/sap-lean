/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Offline dynamic storage allocation. Labels distinguish identical requests.
The input is rational. The comparison may use arbitrary real addresses. -/

namespace DSA

structure Instance (ι : Type) where
  start : ι → ℚ
  stop : ι → ℚ
  height : ι → ℚ
  valid : ∀ i, start i < stop i
  pos : ∀ i, 0 < height i

namespace Instance

variable {ι : Type} (X : Instance ι)

def Active (i : ι) (t : ℚ) : Prop := X.start i ≤ t ∧ t < X.stop i

instance (i : ι) (t : ℚ) : Decidable (X.Active i t) := by unfold Active; infer_instance

def Meet (i j : ι) : Prop := X.start i < X.stop j ∧ X.start j < X.stop i

instance : DecidableRel X.Meet := fun i j => by unfold Meet; infer_instance

theorem meet_symm {i j : ι} (h : X.Meet i j) : X.Meet j i := h.symm

theorem active_start (i : ι) : X.Active i (X.start i) := ⟨le_rfl, X.valid i⟩

theorem meet_of_active {i j : ι} {t : ℚ} (hi : X.Active i t) (hj : X.Active j t) :
    X.Meet i j := ⟨hi.1.trans_lt hj.2, hj.1.trans_lt hi.2⟩

theorem meet_iff {i j : ι} : X.Meet i j ↔ ∃ t, X.Active i t ∧ X.Active j t := by
  constructor
  · intro h
    exact ⟨max (X.start i) (X.start j), ⟨le_max_left _ _, max_lt (X.valid i) h.2⟩,
      ⟨le_max_right _ _, max_lt h.1 (X.valid j)⟩⟩
  · rintro ⟨t, hi, hj⟩
    exact X.meet_of_active hi hj

theorem height_pos (i : ι) : 0 < (X.height i : ℝ) := by exact_mod_cast X.pos i

/-- One bottom per request, independent of time. The bound also covers the empty family. -/
structure Fits (y : ι → ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  bottom : ∀ i, 0 ≤ y i
  top : ∀ i, y i + X.height i ≤ H
  sep : ∀ i j, i ≠ j → X.Meet i j →
    y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i

def Feasible (H : ℝ) : Prop := ∃ y, X.Fits y H

def Optimal (y : ι → ℝ) (H : ℝ) : Prop :=
  X.Fits y H ∧ ∀ T, X.Feasible T → H ≤ T

def Approx (r : ℝ) (y : ι → ℝ) (H : ℝ) : Prop :=
  X.Fits y H ∧ ∀ T, X.Feasible T → H ≤ r * T

variable {X}
theorem Fits.mono {y : ι → ℝ} {H T : ℝ} (h : X.Fits y H) (le : H ≤ T) :
    X.Fits y T := ⟨h.nonneg.trans le, h.bottom, fun i => (h.top i).trans le, h.sep⟩

theorem Fits.height_le {y : ι → ℝ} {H : ℝ} (h : X.Fits y H) (i : ι) :
    (X.height i : ℝ) ≤ H := (le_add_of_nonneg_left (h.bottom i)).trans (h.top i)

variable (X) [Fintype ι]

def live (t : ℚ) : Finset ι := Finset.univ.filter fun i => X.Active i t

@[simp] theorem mem_live {i : ι} {t : ℚ} : i ∈ X.live t ↔ X.Active i t := by simp [live]

/-- The load can be computed without using real arithmetic. -/
def load (t : ℚ) : ℚ := ∑ i ∈ X.live t, X.height i

theorem load_nonneg (t : ℚ) : 0 ≤ X.load t :=
  Finset.sum_nonneg fun i _ => (X.pos i).le

theorem load_mono {s t : ℚ} (h : X.live s ⊆ X.live t) : X.load s ≤ X.load t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => (X.pos i).le

theorem height_le_load {i : ι} {t : ℚ} (hi : X.Active i t) : X.height i ≤ X.load t :=
  Finset.single_le_sum (f := X.height) (fun j _ => (X.pos j).le) (X.mem_live.mpr hi)

theorem load_le_at_start (t : ℚ) :
    X.load t = 0 ∨ ∃ i, X.load t ≤ X.load (X.start i) := by
  by_cases h : (X.live t).Nonempty
  · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (X.live t) X.start h
    refine Or.inr ⟨i, X.load_mono ?_⟩
    intro j hj
    exact X.mem_live.mpr ⟨hm j hj, (X.mem_live.mp hi).1.trans_lt (X.mem_live.mp hj).2⟩
  · exact Or.inl (by simp [load, Finset.not_nonempty_iff_eq_empty.mp h])

def peak : ℚ := (insert 0 (Finset.univ.image (fun i => X.load (X.start i)))).max'
  (Finset.insert_nonempty _ _)

theorem peak_nonneg : 0 ≤ X.peak := Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem load_le_peak (t : ℚ) : X.load t ≤ X.peak := by
  rcases X.load_le_at_start t with h | ⟨i,hi⟩
  · exact h ▸ X.peak_nonneg
  · exact hi.trans (Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun j => X.load (X.start j)) (Finset.mem_univ i))))

theorem height_le_peak (i : ι) : X.height i ≤ X.peak :=
  (X.height_le_load (X.active_start i)).trans (X.load_le_peak _)

theorem peak_pos [Nonempty ι] : 0 < X.peak := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (X.pos i).trans_le (X.height_le_peak i)

theorem peak_le {K : ℚ} (h : ∀ t, X.load t ≤ K) : X.peak ≤ K := by
  apply Finset.max'_le
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact (X.load_nonneg 0).trans (h 0)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact h _

end Instance
end DSA
