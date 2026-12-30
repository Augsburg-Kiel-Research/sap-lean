/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerLists

@[expose] public section

/-! # The list promise for arbitrary distributions on answers

A finite law on answers suffices since only the finitely many queried points
matter. The supporting line is used *before* taking the positive part.
-/

namespace SAP.Lower.Tests

open Finset
noncomputable section
variable {n m : ℕ} (T : Tests n m)

def rejected (a : Finset ℕ) :=
  univ.filter fun k => ((T.opened a).filter fun i => T.rank i = k).card = 4

theorem reward_exact (a : Finset ℕ) :
    reward T.rank (T.opened a) + (T.rejected a).card = (T.opened a).card := by
  have he := card_eq_sum_card_fiberwise
    (show Set.MapsTo T.rank (↑(T.opened a) : Set _)
      (↑(univ : Finset (Fin m)) : Set _) from fun _ _ => mem_univ _)
  unfold rejected reward
  rw [card_filter (fun k => ((T.opened a).filter fun i => T.rank i = k).card = 4) univ, ← sum_add_distrib, he]
  refine sum_congr rfl fun k _ => ?_
  have h := (card_le_card (filter_subset_filter (fun i => T.rank i = k)
    (subset_univ (T.opened a)))).trans (T.four k).le
  split <;> omega

def μ (a : Finset ℕ) : ℝ := (T.opened a).card / (n : ℝ)
def W (a : Finset ℕ) : ℝ := reward T.rank (T.opened a) / (n : ℝ)
def R (a : Finset ℕ) : ℝ := (T.rejected a).card / (m : ℝ)

theorem mean_bounds (hn : 0 < n) (a : Finset ℕ) : 0 ≤ T.μ a ∧ T.μ a ≤ 1 := by
  unfold μ
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (show (T.opened a).card ≤ n by simpa using card_le_univ (T.opened a))

theorem open_eqn (hn : 0 < n) (a : Finset ℕ) : T.W a = T.μ a - T.R a / 4 := by
  have he : (reward T.rank (T.opened a) : ℝ) + (T.rejected a).card = (T.opened a).card :=
    by exact_mod_cast T.reward_exact a
  have hm : 0 < m := by have := T.size; omega
  unfold W μ R
  rw [← he]
  have hs : (n : ℝ) = 4*m := by exact_mod_cast T.size
  rw [hs]
  field_simp
  ring

def FullNo (ξ : ℚ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    ∀ a : Ω → Finset ℕ,
    (∑ i, w i * T.W (a i)) ≤
      (f : ℝ) + slope * max ((∑ i, w i * T.μ (a i)) - t) 0 + ξ

theorem fullNo_of_affine {ξ : ℚ} {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ slope)
    (ha : ∀ a, T.W a ≤ (f : ℝ) + d * (T.μ a - t) + ξ) : T.FullNo ξ := by
  intro Ω _ w hw hs a
  have he := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (ha (a i)) (hw i))
  have hs' : ∀ i, w i * ((f : ℝ) + d * (T.μ (a i) - t) + ξ) =
      w i * ((f : ℝ) - d*t + ξ) + d * (w i * T.μ (a i)) := by intro; ring
  simp only [hs',sum_add_distrib,← sum_mul,← mul_sum,hs] at he
  let z := (∑ i, w i * T.μ (a i)) - t
  have hb := (mul_le_mul_of_nonneg_left (le_max_left z 0) hd).trans
    (mul_le_mul_of_nonneg_right hu (le_max_right z 0))
  unfold z at hb
  linarith

/-- The diagonal Gaussian comparison and its supporting line imply the
full distributional No promise. -/
theorem fullNo_of_comparison (hn : 0 < n) {ξ : ℚ} {Q : ℝ → ℝ} {d : ℝ}
    (hq : (q₀ : ℝ) ≤ Q t) (hd : 0 ≤ d) (hu : d ≤ slope)
    (ht : ∀ s, 0 ≤ s → s ≤ 1 → Q t + 4*(1-d)*(s-t) ≤ Q s)
    (hc : ∀ a, Q (T.μ a) - 4*ξ ≤ T.R a) : T.FullNo ξ := by
  apply T.fullNo_of_affine hd hu
  intro a
  obtain ⟨hl,hr⟩ := T.mean_bounds hn a
  rw [T.open_eqn hn]
  unfold f
  push_cast
  linarith [ht _ hl hr, hc a]

theorem FullNo.uniform {T : Tests n m} {ξ : ℚ} (h : T.FullNo ξ) (hn : 0 < n)
    (D : ℕ) : T.No ξ D := by
  intro a
  by_cases hd : D = 0
  · subst D; simp
  have hw : (∑ _ : Fin D, (D : ℝ)⁻¹) = 1 := by simp [hd]
  have he := h (fun _ : Fin D => (D : ℝ)⁻¹) (fun _ => by positivity) hw a
  have hp : (0 : ℝ) < D*n := by positivity
  have hh := mul_le_mul_of_nonneg_left he hp.le
  have hi : ∀ g : Fin D → ℕ, (D : ℝ)*n * ∑ i, (D : ℝ)⁻¹ * ((g i : ℝ)/n) =
      ↑(∑ i, g i) := by
    intro g
    rw [mul_sum,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by field_simp
  unfold W μ at hh
  rw [hi,mul_add,mul_add,mul_left_comm _ (slope : ℝ),mul_max_of_nonneg _ _ hp.le,
      mul_zero,mul_sub,hi,mul_comm _ (t : ℝ)] at hh
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [Rat.cast_add,Rat.cast_natCast,Rat.cast_mul,Rat.cast_max,Rat.cast_sub,Rat.cast_zero]
  exact hh

end
end SAP.Lower.Tests
