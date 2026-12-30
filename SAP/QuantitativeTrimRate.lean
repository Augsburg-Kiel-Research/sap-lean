/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimUnknown

@[expose] public section

/-!
# Discrete density trimming within one width class

Cap the credited profit at a common price times height. Doubling the
price increases the capped value by at most one threshold payment.
Thirteen doublings suffice, and give a purely rational estimate.
-/
namespace SAP.Quantitative.Trim
open Finset
variable {ι : Type} (X : Instance ι) (s : Finset ι)

def bidders (p : ℚ) := s.filter (fun i => p * X.height i ≤ X.profit i)

def volume (p : ℚ) := p * ∑ i ∈ bidders X s p, X.height i

def bill (p : ℚ) := ∑ i ∈ s, min (X.profit i) (p * X.height i)

def price (i : ι) := X.profit i / X.height i

def revenue := (insert 0 (s.image fun i => volume X s (price X i))).max' (insert_nonempty _ _)

theorem revenue_pos : 0 ≤ revenue X s := le_max' _ _ (mem_insert_self _ _)

theorem revenue_mem :
    revenue X s = 0 ∨ ∃ i ∈ s, volume X s (price X i) = revenue X s := by
  have hm := max'_mem (insert 0 (s.image fun i => volume X s (price X i))) (insert_nonempty _ _)
  exact (mem_insert.mp hm).imp_right mem_image.mp

theorem eligible (p : ℚ) (i : ι) : p * X.height i ≤ X.profit i ↔ p ≤ price X i :=
  (le_div_iff₀ (X.pos _)).symm

theorem threshold (u : Finset ι) (hu : u ⊆ s) (p : ℚ) (hp : 0 ≤ p)
    (h : ∀ i ∈ u, p * X.height i ≤ X.profit i) :
    p * (∑ i ∈ u, X.height i) ≤ revenue X s := by
  by_cases hn : u.Nonempty
  · obtain ⟨i,hi,he⟩ := exists_min_image u (price X) hn
    have hh := (eligible X p i).mp (h i hi)
    have hs : u ⊆ bidders X s (price X i) :=
      fun j hj => mem_filter.mpr ⟨hu hj,(eligible X _ j).mpr (he j hj)⟩
    have hv : volume X s (price X i) ≤ revenue X s :=
      le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun j => volume X s (price X j)) (hu hi)))
    exact le_trans (mul_le_mul hh (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (X.pos j).le))
      (sum_nonneg fun j _ => (X.pos j).le) (hp.trans hh)) hv
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero]
    exact revenue_pos X s

theorem doubling {p : ℚ} (hp : 0 ≤ p) :
    bill X s (2*p) ≤ bill X s p + revenue X s := by
  have h := threshold X s (bidders X s p) (filter_subset _ _) p hp
    (fun _ hi => (mem_filter.mp hi).2)
  apply le_trans _ (add_le_add_right h _)
  unfold bill bidders
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next he =>
    rw [min_eq_right he]
    linarith only [min_le_right (X.profit i) (2*p*X.height i)]
  next he =>
    rw [mul_zero,add_zero,min_eq_left (le_of_not_ge he)]
    exact min_le_left _ _

theorem bill_bound {p : ℚ} (hp : 0 ≤ p) (n : ℕ) :
    bill X s (2^n*p) ≤ p * (∑ i ∈ s, X.height i) + n * revenue X s := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero,bill,mul_sum]
    exact sum_le_sum fun _ _ => min_le_right _ _
  | succ n ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (doubling X s (mul_nonneg (by positivity) hp)).trans (add_le_add_left ih _)

def keep (d : ℚ) := s.filter (fun i => revenue X s/d * X.height i < X.profit i)

theorem kept_size {d : ℚ} (hd : 0 < d) :
    ∑ i ∈ keep X s d, X.height i ≤ d := by
  let u := keep X s d
  by_cases hn : u.Nonempty
  · obtain ⟨i,hi,he⟩ := exists_min_image u (price X) hn
    have hh : revenue X s/d < price X i :=
      (lt_div_iff₀ (X.pos _)).mpr (mem_filter.mp hi).2
    have hv := threshold X s u (filter_subset _ _) (price X i)
      (div_nonneg (revenue_pos X s) hd.le |>.trans hh.le)
      (fun j hj => (eligible X _ j).mpr (he j hj))
    exact (le_of_mul_le_mul_left (hv.trans ((div_lt_iff₀ hd).mp hh).le)
      ((div_nonneg (revenue_pos X s) hd.le).trans_lt hh))
  · change ∑ i ∈ u, X.height i ≤ d
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact hd.le

theorem kept_cost {d : ℚ} (hd : 0 < d) (hw : ∑ i ∈ s, X.height i ≤ 8192*d) :
    X.value s - X.value (keep X s d) ≤ 14*revenue X s := by
  let p := revenue X s / (8192*d)
  have hp : 0 ≤ p := div_nonneg (revenue_pos X s) (by positivity)
  have hb := bill_bound X s hp 13
  have he : 2^13*p = revenue X s/d := by unfold p; ring
  rw [he] at hb
  have hu : p * (∑ i ∈ s, X.height i) ≤ revenue X s :=
    (mul_le_mul_of_nonneg_left hw hp).trans_eq (div_mul_cancel₀ _ (by positivity))
  apply le_trans (b := bill X s (revenue X s/d))
  · unfold Instance.value keep bill
    rw [sum_filter,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    split
    next =>
      rw [sub_self]
      exact le_min (X.profit_nonneg _) (mul_nonneg (div_nonneg (revenue_pos _ _) hd.le) (X.pos _).le)
    next h => rw [sub_zero,min_eq_left (le_of_not_gt h)]
  · norm_num at hb
    linarith only [hb,hu]

end SAP.Quantitative.Trim
