/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileScales

@[expose] public section

/-!
# Near-full recovery using unknown rows

Under the spread estimate the same marked trial can use unit mass.
This yields the alternating-cut and leaf comparisons without invoking
a separate search or knowing the set that satisfies the estimate.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m : ℕ}
    (T : Schedule X m) (ok : ι → Bool) {r a : Answer ι}
    {s : Finset ι} {scale : ℝ}

attribute [local irreducible] bodies optimize

set_option exponentiation.threshold 320 in
theorem strong_bound (ha : Flush X a) (hr : Flush X r)
    (ht : ∀ i ∈ a.tasks, ok i = false) (hp : ∀ i ∈ s, ok i)
    (h : Load X r s) (ho : Bands.Offered X r (stack X a) s)
    (hs : Bands.Spread X r s) :
    X.value a.tasks + (1 - Bands.ε) * X.value s ≤ X.value (weak T ok).tasks := by
  have hh (i : ι) (hi : i ∈ s) : 4*X.height i ≤ width X r i := by
    have hu := (le_div_iff₀ (by positivity : 0 < (2:ℚ)^300)).mp (hs.small i hi)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by norm_num : (4:ℚ) ≤ 2^300) (X.pos _).le).trans hu
  have hb := bodies_bound (levels := widths X) (stack_explicit T ok ha ht)
    h ho hp (mem_insert_self _ _) (fun i _ =>
      width_mem (fun _ => hr.two (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)) i)
    hh (ρ := 1 - Bands.ε) (Or.inr ⟨rfl,hs⟩)
  unfold weak Instance.better
  split
  · exact hb
  next hle => exact hb.trans (le_of_not_ge hle)

theorem strong_score (ha : Flush X a) (hr : Flush X r)
    (ht : ∀ i ∈ a.tasks, ok i = false) (hp : ∀ i ∈ s, ok i)
    (h : Load X r s) (ho : Bands.Offered X r (stack X a) s)
    (hs : Bands.Spread X r s) (hsc : 0 ≤ scale) :
    scale*(X.value (stack X a).tasks:ℝ) + (1-1/2^9)*(scale*(X.value s:ℝ)) ≤
      scale*(X.value (weak T ok).tasks:ℝ) := by
  have hv := strong_bound T ok ha hr ht hp h ho hs
  unfold Bands.ε at hv
  rw [mul_left_comm (1-1/2^9:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ hsc
  have hc := (Rat.cast_le (K := ℝ)).mpr hv
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat] at hc
  exact hc

end SAP.Quantitative.Path.Sweep
