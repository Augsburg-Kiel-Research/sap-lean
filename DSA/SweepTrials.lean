/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepRecover
public import DSA.Bounds
public import DSA.Scale
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-!
# Geometric trials and the final approximation calculation

The executable outer loop takes a trial routine and never queries the
optimum. Its correctness needs one successful comparison at the first
guess reaching the optimum. The routine may also succeed earlier.
The number of trial calls is at most 1 + D (1 + floor(log₂ n)).
-/

namespace DSA.Sweep

variable {ι α : Type} [Fintype ι] (X : Instance ι)

/-- Start at the peak and increase by a factor 1 + 1/D. -/
def guess (D i : ℕ) : ℚ := X.peak * (1 + 1 / (D : ℚ))^i

def lastTrial (n D : ℕ) : ℕ := D * (n.log2 + 1)

/-- The payload may contain both the constructed height and the bottoms. -/
def firstSuccess (D : ℕ) (trial : ℚ → Option α) : Option (ℚ × α) :=
  (List.range (lastTrial (Fintype.card ι) D + 1)).findSome? fun i =>
    (trial (guess X D i)).map fun v => (guess X D i, v)

theorem guess_mono {D i j : ℕ} (h : i ≤ j) : guess X D i ≤ guess X D j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) h)
    X.peak_nonneg

theorem guess_last {D : ℕ} (hD : 0 < D) :
    (Fintype.card ι : ℚ) * X.peak ≤ guess X D (lastTrial (Fintype.card ι) D) := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have h2 : (2 : ℚ) ≤ (1 + 1 / (D : ℚ))^D := by
    have hu := one_add_mul_le_pow (a := 1 / (D : ℚ)) (by linarith [one_div_pos.mpr hd]) D
    rw [mul_one_div_cancel hd.ne'] at hu
    norm_num at hu
    simpa [one_div] using hu
  rw [guess, lastTrial, pow_mul, mul_comm _ X.peak]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀ (by norm_num) h2 _)) X.peak_nonneg
  exact_mod_cast (Nat.lt_log2_self (n := Fintype.card ι)).le

/-- Only indices up to a known successful index can be returned. -/
private theorem first_index {D k : ℕ} {trial : ℚ → Option α} {v : α}
    (hk : k ≤ lastTrial (Fintype.card ι) D) (hv : trial (guess X D k) = some v) :
    ∃ i ≤ k, ∃ w, firstSuccess X D trial = some (guess X D i, w) ∧
                   trial (guess X D i) = some w := by
  let f := fun j => (trial (guess X D j)).map fun a => (guess X D j, a)
  let N := lastTrial (Fintype.card ι) D + 1
  have hmem : k ∈ List.range N := List.mem_range.mpr (Nat.lt_succ_iff.mpr hk)
  have he : f k = some (guess X D k, v) := by simp [f, hv]
  cases hs : (List.range N).findSome? f with
  | none =>
    have h := List.findSome?_eq_none_iff.mp hs k hmem
    simp [he] at h
  | some p =>
    obtain ⟨as, i, bs, hl, hi, hnone⟩ := List.findSome?_eq_some_iff.mp hs
    have hsort : (List.range N).Pairwise (· < ·) := List.pairwise_lt_range
    rw [hl] at hmem hsort
    have hik : i ≤ k := by
      rcases List.mem_append.mp hmem with h | h
      · have hk' := hnone k h
        simp [he] at hk'
      · rcases List.mem_cons.mp h with rfl | h
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (List.pairwise_append.mp hsort).2.1).1 k h).le
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨i, hik, w, hs, hw⟩

theorem first_near {D : ℕ} (hD : 0 < D) {trial : ℚ → Option α}
    {C : ℚ} {y : ι → ℝ} (opt : X.Optimal y C)
    (success : ∀ H, C ≤ H → H ≤ (1 + 1 / (D : ℚ))*C → ∃ v, trial H = some v) :
    ∃ H v, firstSuccess X D trial = some (H, v) ∧ trial H = some v ∧
      X.peak ≤ H ∧ H ≤ (1 + 1 / (D : ℚ))*C := by
  have hc : C ≤ (Fintype.card ι : ℚ) * X.peak := by
    exact_mod_cast opt.2 _ X.feasible_card_peak
  have hlast := hc.trans (guess_last X hD)
  have hex : ∃ i, C ≤ guess X D i := ⟨_, hlast⟩
  let k := Nat.find hex
  have hk : k ≤ lastTrial (Fintype.card ι) D := Nat.find_min' hex hlast
  have hkc : C ≤ guess X D k := Nat.find_spec hex
  have hnear : guess X D k ≤ (1 + 1 / (D : ℚ))*C := by
    have hpos : (0 : ℚ) ≤ 1 + 1 / (D : ℚ) := by positivity
    cases he : k with
    | zero =>
      have hp : X.peak ≤ C := by exact_mod_cast opt.1.peak_le
      have hn := X.peak_nonneg.trans hp
      simpa [guess] using hp.trans (le_mul_of_one_le_left hn
        (show (1 : ℚ) ≤ 1 + 1 / (D : ℚ) from le_add_of_nonneg_right (by positivity)))
    | succ i =>
      have hi : i < Nat.find hex := by change i < k; omega
      have prev : guess X D i < C := lt_of_not_ge (Nat.find_min hex hi)
      rw [guess, pow_succ, ← mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left prev.le hpos
  obtain ⟨v, hv⟩ := success _ hkc hnear
  obtain ⟨i, hik, w, hs, hw⟩ := first_index X hk hv
  refine ⟨_, _, hs, hw, ?_, (guess_mono X hik).trans hnear⟩
  simpa [guess] using (guess_mono X (D := D) (Nat.zero_le i))

/-- The precision parameters used to generate trials. -/
def D (ε : ℚ) : ℕ := 1024 * ⌈1 / ε⌉₊

def theta (ε : ℚ) : ℚ := 1 / (D ε : ℚ)

theorem D_pos {ε : ℚ} (hε : 0 < ε) : 0 < D ε :=
  Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (one_div_pos.mpr hε))

theorem theta_le {ε : ℚ} (hε : 0 < ε) : theta ε ≤ 1 / 1024 ∧ 150 * theta ε ≤ ε := by
  let d := ⌈1 / ε⌉₊
  have hd : (1 : ℚ) ≤ d := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (one_div_pos.mpr hε)).ne')
  have hp : (0 : ℚ) < d := by linarith
  have ht : theta ε = 1 / (1024*(d : ℚ)) := by simp [theta, D, d]
  rw [ht]
  constructor
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have hh : 1 / (d : ℚ) ≤ ε := (one_div_le hp hε).mpr (Nat.le_ceil _)
    refine le_trans ?_ hh
    field_simp
    norm_num

/-- Executable outer loop. The trial returns an actual height and the
associated rational bottoms, so the guessed height can be discarded. -/
def run (ε : ℚ) (trial : ℚ → Option (ℚ × (ι → ℚ))) : Option (ℚ × (ι → ℚ)) :=
  (firstSuccess X (D ε) trial).map Prod.snd

/-- The two requirements on the trial routine are stated explicitly.
Completeness is needed only for a guess at least the optimum. The output
must be feasible, with the reconstruction height bound, even if a smaller
guess succeeds. -/
theorem run_approx {ε a τ : ℚ} (hε : 0 < ε)
    (ha : 0 ≤ a) (hat : a ≤ theta ε) (htau : 0 ≤ τ) (hta : 2*τ ≤ a)
    {trial : ℚ → Option (ℚ × (ι → ℚ))}
    (complete : ∀ H : ℚ, X.Feasible H → ∃ v, trial H = some v)
    (sound : ∀ H C y, X.peak ≤ H → trial H = some (C, y) →
      X.Fits (fun i => (y i : ℝ)) C ∧
      C ≤ ((1+4*a)*(1+theta ε)*H*(1+τ))*((1+a)*(1+a+128*theta ε))) :
    ∃ C y, run X ε trial = some (C, y) ∧ X.Approx (1+ε) (fun i => (y i : ℝ)) C := by
  classical
  obtain ⟨C, y, _, ho⟩ := X.rationalSearch_optimal
    (Finset.nodup_toList (Finset.univ : Finset ι)) (by simp)
  have hc : 0 ≤ C := by exact_mod_cast ho.1.nonneg
  obtain ⟨H, ⟨c, z⟩, hs, hv, hl, hu⟩ := first_near X (D_pos hε) (trial := trial) ho
    (fun H hH _ => complete H ⟨_, ho.1.mono (by exact_mod_cast hH)⟩)
  obtain ⟨hz, hheight⟩ := sound H c z hl hv
  refine ⟨c, z, ?_, hz, ?_⟩
  · simp [run, hs]
  · have hb := reconstruction_bound ha hat (theta_le hε).1 htau hta hc
      (X.peak_nonneg.trans hl) hu (le_refl _)
    have hfinal : c ≤ (1+ε)*C :=
      (hheight.trans hb).trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (theta_le hε).2 _) hc)
    intro T ht
    have hh : (c : ℝ) ≤ (1 + (ε : ℝ)) * C := by exact_mod_cast hfinal
    exact hh.trans (mul_le_mul_of_nonneg_left (ho.2 T ht) (by positivity))

end DSA.Sweep
