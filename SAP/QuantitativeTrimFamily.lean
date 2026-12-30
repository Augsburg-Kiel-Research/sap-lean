/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimSpread

@[expose] public section

/-!
# The cost of the twenty-nine scales

The estimate only needs a per-family reward covering the minimum
local deletion cost divided by 86000. This treats the family choices
as comparison witnesses and leaves the search independent of them.
-/
noncomputable section
namespace SAP.Quantitative.Trim
open Finset Rows
variable {ι : Type} [DecidableEq ι] {X : Instance ι} {a : Answer ι}
    {s : Finset ι} {start marks : ι → ℕ} {scale : ℝ}

theorem aggregate (hm : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2^28) (hw : 0 ≤ scale)
    (hc : ∀ j p, scale*(cost X a (sample s start marks j p):ℝ) ≤ 2*E*44002) :
    ∃ u ⊆ s, Bands.Spread X a u ∧
      scale*((X.value s:ℝ) - X.value u) ≤ densityBudget := by
  let v (j p : ℕ) := best X a (sample s start marks j p)
  have hs : ∀ j p, v j p ⊆ sample s start marks j p := fun _ _ => (best_spec _ _ _).1
  refine ⟨kept s v,filter_subset _ _,spread _ _ _ _ (fun _ _ => (best_spec _ _ _).2.1),?_⟩
  have hh := loss (X := X) hm hs
  have he : scale * avg (fun j p => (X.value (sample s start marks j p):ℝ) - X.value (v j p)) =
      avg (fun j p => scale * (cost X a (sample s start marks j p):ℝ)) := by
    simp only [avg,mul_sum,← mul_div_assoc,cost,v,Rat.cast_sub]
  have ha := avg_mono (h := fun _ _ => 2*E*44002) hc
  rw [← he,avg_const] at ha
  have hh' := (mul_le_mul_of_nonneg_left hh hw).trans ha
  unfold densityBudget
  linarith only [hh']

omit [DecidableEq ι] in
theorem fee {out : Answer ι} (hw : 0 ≤ scale)
    (hl : 2-E ≤ scale*(X.value a.tasks:ℝ)) (hu : scale*(X.value out.tasks:ℝ) ≤ 2+b)
    (hc : X.value a.tasks + cost X a s/86000 ≤ X.value out.tasks) :
    scale*(cost X a s:ℝ) ≤ 2*E*44002 := by
  have he := Rat.cast_le (K := ℝ) |>.mpr hc
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at he
  have hh : 86000*(E+b) ≤ 2*E*44002 := by norm_num [b,E]
  linarith only [mul_le_mul_of_nonneg_left he hw,hh,hl,hu]

end SAP.Quantitative.Trim
