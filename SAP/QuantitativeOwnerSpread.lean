/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPlan

@[expose] public section

/-!
Proportional distribution on a set of cells and a bound on local density.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
namespace Rack
variable {ι : Type} {X : Instance ι} {Z : Rack} {u : Finset ι}
    {opts opt₁ opt₂ : ι → Finset Z.Id} {credit credit₁ credit₂ : ι → ℚ}
    {cap cap₁ cap₂ : Z.Id → ℚ}


def distribute (Z : Rack) (s : Finset Z.Id) (w : Z.Id → ℚ) (a : ℚ) (p : Z.Id) :=
  if p ∈ s then a/(s.sum w) * w p else 0

variable {s : Finset Z.Id} {w : Z.Id → ℚ} {a : ℚ} {p : Z.Id}

theorem dist_zero (hp : p ∉ s) : Z.distribute s w a p = 0 := ite_eq_right hp
theorem dist_at (hp : p ∈ s) : Z.distribute s w a p = a/(s.sum w)*w p := ite_eq_left hp

theorem dist_pos (hw : ∀ p, 0 ≤ w p) (ha : 0 ≤ a) : 0 ≤ Z.distribute s w a p := by
  unfold distribute
  split
  · exact mul_nonneg (div_nonneg ha (sum_nonneg fun p _ => hw p)) (hw p)
  exact le_rfl

theorem dist_mem (h : 0 < Z.distribute s w a p) : p ∈ s :=
  by_contra fun hp => h.ne' (dist_zero hp)

theorem dist_sum (h : 0 < s.sum w) :
    ∑ p, Z.distribute s w a p = a := by
  unfold distribute
  rw [← sum_filter,show univ.filter (fun p => p ∈ s) = s by ext; simp,← mul_sum,
    div_mul_cancel₀ _ h.ne']

theorem dist_bound (h : a ≤ s.sum w) (hw : ∀ p, 0 ≤ w p) :
    Z.distribute s w a p ≤ w p := by
  by_cases hp : p ∈ s
  · rw [dist_at hp]
    rcases (sum_nonneg (s := s) (f := w) fun p _ => hw p).eq_or_lt with he|he
    · rw [← he,div_zero,zero_mul]
      exact hw p
    exact mul_le_of_le_one_left (hw p) ((div_le_iff₀ he).mpr (by simpa using h))
  rw [dist_zero hp]
  exact hw p

variable {rate K l r q : ℚ} {m : ℕ} {scale : ι → ℚ}

structure Cumulative (X : Instance ι) (u : Finset ι) (scale : ι → ℚ) (K : ℚ) : Prop where
  pos : ∀ i ∈ u, 0 < scale i
  peak : ∀ v ⊆ u, ∀ t, (∀ i ∈ v, X.Active i t) →
    ∀ z, 0 < z → (∀ i ∈ v, scale i ≤ z) → v.sum X.height ≤ K*z

theorem Cumulative.local_sum (h : Cumulative X u scale K)
    (hl : 0 < l) (hr : 0 < r) (hm : r ≤ l*(101/100)^m)
    {s' : Finset ι} (hv : s' ⊆ u) {t : ℚ} (ht : ∀ i ∈ s', X.Active i t)
    {z : ℚ} (hz : 0 < z) (hb : ∀ i ∈ s', l*scale i ≤ z ∧ z ≤ r*scale i) :
    (∑ i ∈ s', X.height i / scale i) ≤ (1+m/100)*K := by
  apply density (div_pos hz hr) (div_pos hz hl) (fun i _ => (X.pos i).le)
    (fun i hi => (div_le_iff₀' hr).mpr (hb _ hi).2)
    (fun i hi => (le_div_iff₀' hl).mpr (hb _ hi).1)
    (fun v hv' => h.peak v (hv'.trans hv) t (fun _ hi => ht _ (hv' hi))) m
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hl hr]
  exact (mul_le_mul_of_nonneg_left hm hz.le).trans_eq (by ring)

end Rack
end
end SAP.Quantitative.Owner
