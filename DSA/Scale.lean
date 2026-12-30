/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Integer
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace DSA.Instance

variable {ι : Type} {X Y : Instance ι} {y : ι → ℝ} {H : ℝ}

/-- Dilation and trimming. The same proof also allows removing conflicts. -/
theorem Fits.dilate (hy : X.Fits y H) {c : ℝ} (hc : 0 ≤ c)
    (meet : ∀ i j, Y.Meet i j → X.Meet i j)
    (height : ∀ i, (Y.height i : ℝ) ≤ c * X.height i) :
    Y.Fits (fun i => c * y i) (c * H) := by
  have step (i : ι) (z : ℝ) (hz : y i + X.height i ≤ z) :
      c * y i + Y.height i ≤ c * z := by
    apply (add_le_add_right (height i) _).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hz hc
  refine ⟨mul_nonneg hc hy.nonneg, fun i => mul_nonneg hc (hy.bottom i),
    fun i => step i _ (hy.top i), ?_⟩
  intro i j hij hm
  exact (hy.sep i j hij (meet i j hm)).imp (step i _) (step j _)

variable (X)

/-- Keep lifetimes and change only heights. -/
def resize (v : ι → ℚ) (pos : ∀ i, 0 < v i) : Instance ι :=
  ⟨X.start, X.stop, v, X.valid, pos⟩

def scale (q : ℚ) (hq : 0 < q) : Instance ι :=
  X.resize (fun i => q * X.height i) fun i => mul_pos hq (X.pos i)

@[simp] theorem scale_height (q : ℚ) (hq : 0 < q) (i : ι) :
    (X.scale q hq).height i = q * X.height i := rfl

theorem scale_fits {q : ℚ} (hq : 0 < q) (hy : X.Fits y H) :
    (X.scale q hq).Fits (fun i => q * y i) (q * H) :=
  hy.dilate (by exact_mod_cast hq.le) (fun _ _ h => h) (by simp)

theorem unscale_fits {q : ℚ} (hq : 0 < q) (hy : (X.scale q hq).Fits y H) :
    X.Fits (fun i => y i / q) (H / q) := by
  have pos : 0 < (q : ℝ) := by exact_mod_cast hq
  have h : X.Fits (fun i => (q : ℝ)⁻¹ * y i) ((q : ℝ)⁻¹ * H) :=
    hy.dilate (inv_nonneg.mpr pos.le) (fun _ _ hm => hm)
      (by intro i; simp [inv_mul_cancel_left₀ pos.ne'])
  simpa only [div_eq_inv_mul] using h

variable [Fintype ι]

theorem scale_load (q : ℚ) (hq : 0 < q) (t : ℚ) :
    (X.scale q hq).load t = q * X.load t := by
  change ∑ i ∈ X.live t, q * X.height i = _
  rw [load, Finset.mul_sum]

theorem scale_peak (q : ℚ) (hq : 0 < q) :
    (X.scale q hq).peak = q * X.peak := by
  apply le_antisymm
  · apply peak_le
    intro t
    rw [scale_load]
    exact mul_le_mul_of_nonneg_left (X.load_le_peak t) hq.le
  · rw [mul_comm, ← le_div_iff₀ hq]
    apply peak_le
    intro t
    rw [le_div_iff₀ hq, mul_comm, ← scale_load X q hq]
    exact load_le_peak _ _

/-- An exact common denominator. Its numerical value is not a suitable
parameter for the approximation scheme. -/
def denominator : ℕ := ∏ i, (X.height i).den

theorem denominator_pos : 0 < X.denominator :=
  Finset.prod_pos fun i _ => Rat.den_pos (X.height i)

theorem grid_pos : 0 < (X.denominator : ℚ) := by exact_mod_cast X.denominator_pos

def numerators (i : ι) : ℕ :=
  (X.height i).num.toNat * (X.denominator / (X.height i).den)

theorem common_grid : (X.scale X.denominator X.grid_pos).Integral X.numerators := by
  intro i
  have hd : (X.height i).den ∣ X.denominator :=
    Finset.dvd_prod_of_mem (fun j => (X.height j).den) (Finset.mem_univ i)
  have he : ((X.height i).num.toNat : ℚ) = (X.height i).num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (X.pos i).le)]
  have he' : ((X.height i).den : ℚ) * ↑(X.denominator / (X.height i).den) =
      (X.denominator : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hd
  have hn : ((X.height i).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero _
  rw [scale_height, numerators, Nat.cast_mul, he, ← he']
  have hh := (div_eq_iff hn).mp (Rat.num_div_den (X.height i))
  rw [hh]
  ring

/-- Exact rational algorithm for a list of labels. It is also a reference
implementation for tests on small instances. -/
def rationalSearch [DecidableEq ι] (ids : List ι) : Option (ℚ × (ι → ℚ)) :=
  ((X.scale X.denominator X.grid_pos).exactSearch X.numerators ids).map
    fun p => ((p.1 : ℚ) / X.denominator, fun i => (p.2 i : ℚ) / X.denominator)

theorem rationalSearch_optimal [DecidableEq ι] {ids : List ι} (hn : ids.Nodup)
    (all : ∀ i, i ∈ ids) :
    ∃ C x, X.rationalSearch ids = some (C, x) ∧ X.Optimal (fun i => (x i : ℝ)) C := by
  obtain ⟨C, x, he, hx, best⟩ := X.common_grid.search hn all
  unfold rationalSearch
  rw [he]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simpa using X.unscale_fits X.grid_pos hx
  · rintro T ⟨z, hz⟩
    have le := best _ ⟨_, X.scale_fits X.grid_pos hz⟩
    dsimp
    rw [Rat.cast_div, div_le_iff₀ (by exact_mod_cast X.grid_pos), mul_comm T]
    simpa using le

theorem exists_optimal : ∃ C x, X.Optimal x C := by
  classical
  obtain ⟨C, x, _, he⟩ := X.rationalSearch_optimal
    (Finset.nodup_toList (Finset.univ : Finset ι)) (by simp)
  exact ⟨_, _, he⟩

end DSA.Instance
