/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Coloring
public import DSA.SweepOrder
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Exact optimization when the heights are integers

A single application of flooring is enough, even for an arbitrary real
comparison packing. The sweep returns the original labels and their
addresses. The ceiling and the number of placement trials depend on
the integer peak and the number of requests.
-/

namespace DSA.Instance
open DSA.Sweep

variable {ι : Type} {X : Instance ι} {h : ι → ℕ} {y : ι → ℝ} {H : ℝ}

def Integral (X : Instance ι) (h : ι → ℕ) : Prop := ∀ i, X.height i = h i

theorem Integral.unit (hh : X.Integral h) (i : ι) : 1 ≤ X.height i := by
  have hp := X.pos i
  rw [hh i] at hp ⊢
  have hn : 0 < h i := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ h i from hn)

theorem Integral.floor (hh : X.Integral h) (hy : X.Fits y H) (ids : List ι) :
    Valid X.Meet h ⌊H⌋₊ ids (fun i => ⌊y i⌋₊) := by
  have step (i : ι) (z : ℝ) (hz : y i + X.height i ≤ z) :
      ⌊y i⌋₊ + h i ≤ ⌊z⌋₊ := by
    rw [hh i, Rat.cast_natCast] at hz
    rw [← Nat.floor_add_natCast (hy.bottom i)]
    exact Nat.floor_mono hz
  refine ⟨fun i _ => step i _ (hy.top i), ?_⟩
  intro i _ j _ hij hm
  exact (hy.sep i j hij hm).imp (step i _) (step j _)

theorem Integral.fits (hh : X.Integral h) {ids : List ι} (all : ∀ i, i ∈ ids)
    {C : ℕ} {x : ι → ℕ} (hx : Valid X.Meet h C ids x) :
    X.Fits (fun i => (x i : ℝ)) C := by
  have step (i : ι) (z : ℕ) (hz : x i + h i ≤ z) : (x i : ℝ) + X.height i ≤ z := by
    rw [hh i, Rat.cast_natCast]
    exact_mod_cast hz
  refine ⟨Nat.cast_nonneg _, fun i => Nat.cast_nonneg _, fun i => step i _ (hx.1 i (all i)), ?_⟩
  intro i j hij hm
  exact (hx.2 i (all i) j (all j) hij hm).imp (step i _) (step j _)

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem Integral.floor_fits (hh : X.Integral h) (hy : X.Fits y H) :
    X.Fits (fun i => (⌊y i⌋₊ : ℝ)) H := by
  classical
  have all : ∀ i : ι, i ∈ (Finset.univ : Finset ι).toList := by simp
  exact (hh.fits all (hh.floor hy _)).mono (Nat.floor_le hy.nonneg)

/-- Search capacities from zero up through the square of the rounded peak. -/
def exactSearch (X : Instance ι) (h : ι → ℕ) (ids : List ι) : Option (ℕ × (ι → ℕ)) :=
  optimize X.Meet h (⌈X.peak⌉₊ ^ 2) (X.arrivals ids)

theorem Integral.search (hh : X.Integral h) {ids : List ι} (hn : ids.Nodup)
    (all : ∀ i, i ∈ ids) :
    ∃ C x, X.exactSearch h ids = some (C, x) ∧ X.Optimal (fun i => (x i : ℝ)) C := by
  have hn' := X.arrivals_nodup hn
  obtain ⟨y, hy⟩ := X.feasible_square hh.unit (Nat.le_ceil X.peak)
  have hv := hh.floor hy (X.arrivals ids)
  rw [← Nat.cast_pow, Nat.floor_natCast] at hv
  obtain ⟨C, x, he⟩ := optimize_complete hn' hv
  obtain ⟨_, hx, best⟩ := optimize_sound hn' he
  refine ⟨C, x, he, hh.fits (fun i => X.mem_arrivals.mpr (all i)) hx, ?_⟩
  rintro T ⟨z, hz⟩
  exact (Nat.cast_le.mpr (best _ _ (hh.floor hz _))).trans (Nat.floor_le hz.nonneg)

theorem Integral.trials (hh : X.Integral h) {ids : List ι} (hn : ids.Nodup) :
    let K := ⌈X.peak⌉₊
    X.allTrials h (K ^ 2) ids ≤ (K ^ 2 + 1) * (ids.length * (K ^ 2 + 1) ^ K) :=
  X.allTrials_le h _ hn (X.card_live_le hh.unit (Nat.le_ceil X.peak))

end DSA.Instance
