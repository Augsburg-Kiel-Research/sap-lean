/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerCeilingLoad

@[expose] public section

/-!
A geometric subdivision proof of the required density estimate, entirely over rational numbers.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} {u : Finset ι} {h s : ι → ℚ} {K a b : ℚ}

theorem sum_div (u : Finset ι) (h : ι → ℚ) (b : ℚ) : u.sum h / b = ∑ i ∈ u, h i/b := by
  simp only [div_eq_mul_inv,sum_mul]

theorem density_aux (_ha : 0 < a)
    (hp : ∀ i ∈ u, 0 ≤ h i) (hs : ∀ i ∈ u, a ≤ s i)
    (hc : ∀ v ⊆ u, ∀ z : ℚ, 0 < z → (∀ i ∈ v, s i ≤ z) → v.sum h ≤ K*z)
    (m : ℕ) (hb : 0 < b) (hu : ∀ i ∈ u, s i ≤ b) (hr : b ≤ a*(101/100)^m) :
    (∑ i ∈ u, h i/s i) ≤ m*K/100 + (u.sum h)/b := by
  induction m generalizing u b with
  | zero =>
    simp only [pow_zero,mul_one] at hr
    simp only [Nat.cast_zero,zero_mul,zero_div,zero_add,sum_div]
    exact sum_le_sum (fun i hi => div_le_div_of_nonneg_left (hp i hi) hb (hr.trans (hs i hi)))
  | succ m ih =>
    let r := b*100/101
    have hr' : 0 < r := by unfold r; positivity
    have hrm : r ≤ a*(101/100)^m := by
      rw [pow_succ,← mul_assoc] at hr
      unfold r
      linarith only [hr]
    let p := fun i => s i ≤ r
    let v := u.filter p
    have hv : v ⊆ u := filter_subset _ _
    have he := ih (fun i hi => hp _ (hv hi)) (fun i hi => hs _ (hv hi))
      (fun w hw => hc w (hw.trans hv)) hr' (fun i hi => (mem_filter.mp hi).2) hrm
    have he' : (∑ i ∈ u.filter (fun i => ¬ p i), h i/s i) ≤
        (u.filter (fun i => ¬ p i)).sum h / r := by
      rw [sum_div]
      exact sum_le_sum (fun i hi => div_le_div_of_nonneg_left (hp _ (mem_filter.mp hi).1)
        hr' (le_of_not_ge (mem_filter.mp hi).2))
    have step : u.sum h/r ≤ K/100 + u.sum h/b := by
      have hh := hc u (Subset.refl _) b hb hu
      unfold r
      field_simp
      linarith only [hh]
    have hsum : v.sum h / r + (u.filter fun i => ¬ p i).sum h / r = u.sum h/r := by
      rw [← add_div,sum_filter_add_sum_filter_not]
    rw [← sum_filter_add_sum_filter_not u p (fun i => h i/s i),Nat.cast_succ]
    linarith only [he,he',hsum,step]

theorem density (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ i ∈ u, 0 ≤ h i) (hs : ∀ i ∈ u, a ≤ s i) (hu : ∀ i ∈ u, s i ≤ b)
    (hc : ∀ v ⊆ u, ∀ z : ℚ, 0 < z → (∀ i ∈ v, s i ≤ z) → v.sum h ≤ K*z)
    (m : ℕ) (hr : b ≤ a*(101/100)^m) :
    (∑ i ∈ u, h i/s i) ≤ (1+m/100)*K := by
  have he := density_aux ha hp hs hc m hb hu hr
  have hf := (div_le_iff₀ hb).mpr (hc u (Subset.refl _) b hb hu)
  linarith only [he,hf]

end
end SAP.Quantitative.Owner
