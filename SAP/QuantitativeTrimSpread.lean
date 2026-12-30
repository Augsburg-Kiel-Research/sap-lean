/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimAverage

@[expose] public section

/-!
# From per-family cost estimates to spread

The local mark families may overlap. Charging only bodies that fail
to survive with a quarter of the total mass controls both the profit
loss and all simultaneous loads, at all real input scales.
-/
noncomputable section
namespace SAP.Quantitative.Trim
open Finset Rows
variable {ι : Type} [DecidableEq ι] (X : Instance ι) (a : Answer ι)
    (s : Finset ι) (v : ℕ → ℕ → Finset ι)

def kept := s.filter (fun i => 1/4 ≤ mass v i)

theorem positive_mass {i : ι} (h : 0 < mass v i) : ∃ j p, i ∈ v j p := by
  by_contra! hh
  simp [mass,avg,hh] at h

theorem spread (hv : ∀ j p, Thin X a (v j p)) : Bands.Spread X a (kept s v) := by
  constructor
  · intro i hi
    obtain ⟨j,p,h⟩ := positive_mass v ((by norm_num : (0:ℝ) < 1/4).trans_le (mem_filter.mp hi).2)
    exact (hv j p).tiny _ h
  · intro t z hz
    let u := (kept s v).filter (counts X a t z)
    let w (i : ι) := (X.height i:ℝ)
    have h₁ : ∑ i ∈ u, (1/4:ℝ)*w i ≤ ∑ i ∈ u, mass v i*w i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (mem_filter.mp (mem_filter.mp hi).1).2 (X.height_pos i).le
    rw [← mul_sum,mass_sum] at h₁
    have h₂ : avg (fun j p => ∑ i ∈ u.filter (fun i => i ∈ v j p), w i) ≤
        avg (fun _ _ => ((z/464:ℚ):ℝ)) := by
      apply avg_mono
      intro j p
      have hs : u.filter (fun i => i ∈ v j p) ⊆ (v j p).filter (counts X a t z) :=
        fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2⟩
      have hb := (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (X.pos i).le)).trans
        ((hv j p).load t z hz)
      simpa only [w,Rat.cast_sum] using Rat.cast_le (K := ℝ) |>.mpr hb
    rw [avg_const,Rat.cast_div,Rat.cast_ofNat] at h₂
    change ∑ i ∈ u, X.height i ≤ z/4
    apply Rat.cast_le (K := ℝ) |>.mp
    rw [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat]
    unfold w at *
    linarith only [h₁,h₂]

theorem weighted (hs : ∀ j p, v j p ⊆ s) :
    (∑ i ∈ s, mass v i * (X.profit i:ℝ)) = avg (fun j p => (X.value (v j p):ℝ)) := by
  rw [mass_sum]
  have he (j p : ℕ) : s.filter (fun i => i ∈ v j p) = v j p := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨hs j p hi,hi⟩⟩
  simp only [he,Windows.cast_profit]

variable {X a s v} {start marks : ι → ℕ}

theorem loss (hm : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2^28)
    (hs : ∀ j p, v j p ⊆ sample s start marks j p) :
    ((X.value s:ℝ) - X.value (kept s v))/4 ≤
      avg (fun j p => (X.value (sample s start marks j p):ℝ) - X.value (v j p)) := by
  have ha (j p : ℕ) : sample s start marks j p ⊆ s := filter_subset _ _
  rw [← avg_sub,← weighted X s _ ha,← weighted X s _ (fun j p => (hs j p).trans (ha j p)),
    Windows.cast_profit,Windows.cast_profit,kept,sum_filter,← sum_sub_distrib,
    div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have hn := Rat.cast_nonneg (K := ℝ) |>.mpr (X.profit_nonneg i)
  split
  next =>
    have hg : mass v i ≤ mass (sample s start marks) i := by
      apply avg_mono
      intro j p
      by_cases he : i ∈ v j p
      · simp [he,hs j p he]
      · simp [he]; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_right hg hn]
  next he =>
    have hg := sampled s start marks hi (hm _ hi).1 (hm _ hi).2
    linarith only [mul_le_mul_of_nonneg_right hg hn,
      mul_le_mul_of_nonneg_right (lt_of_not_ge he).le hn]

end SAP.Quantitative.Trim
