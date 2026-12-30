/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerShallow

@[expose] public section

/-!
Ordinary requests receive unit mass in either layout.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}
variable {Z : Rack} {u : Finset ι}

theorem size_band {d : Bool} {l r : ℚ} (hi : i ∈ Q.S) (hl : 1/2^55 ≤ l) (hr : r ≤ 1)
    (hf : U.Free i d (l*U.size i) (r*U.size i)) : U.Band i (U.size i) l r d := by
  have hp := U.size_pos hi
  refine ⟨hf,?_,mul_le_of_le_one_left hp.le hr,?_⟩
  · rw [div_eq_inv_mul,← one_div]
    exact mul_le_mul_of_nonneg_right hl hp.le
  linarith only [hp]

end Layout

namespace Data
def ordinary (Q : Data ι) (c : Paint) := Q.S \ (Q.charged c ∪ Q.border c)
end Data

namespace Layout
variable {U : Layout Q c} {u : Finset ι} {Z : Rack} {i : ι}

def low (U : Layout Q c) (i : ι) := ∃ d, U.Band i (U.size i) (1/100) (1/50) d

theorem standard (U : Layout Q c) (hi : i ∈ Q.ordinary c) :
    Q.s i ≤ 2*U.size i ∧ (U.low i ∨ U.Band i (U.size i) (1-3*κ) (1-2*κ) Q.a) := by
  obtain ⟨hs,hx⟩ := mem_sdiff.mp hi
  have hp := (Data.boundsS hs).1
  have he (h : (1-1/2^37)*Q.s i ≤ U.size i) : Q.s i ≤ 2*U.size i :=
    by linarith only [h,hp]
  have low (d : Bool) (h : U.Free i d (U.size i/100) (U.size i/50)) : U.low i := by
    refine ⟨d,U.size_band hs (by norm_num) (by norm_num) ?_⟩
    rw [one_div_mul_eq_div,one_div_mul_eq_div]
    exact h
  rcases mem_union.mp hs with hh|hh
  · obtain ⟨h,hf⟩ := U.uncharged hh (fun h => hx (mem_union_left _ h))
      (fun h => hx (mem_union_right _ h))
    exact ⟨he h,hf.imp (low _) (U.size_band hs (by norm_num [κ]) (by norm_num [κ]))⟩
  obtain ⟨h,hf⟩ := U.ceiling hh
  exact ⟨he h,.inl (low _ hf)⟩

theorem ordinary_plan (hu : ∀ i ∈ u, U.Good Z i)
    (hf : ∀ i ∈ u, i ∈ Q.ordinary c) :
    U.Can Z u (fun _ => 1) (fun _ => 1/1000) := by
  have hc (v : Finset ι) (hv : v ⊆ u) := Data.by_peak (u := v)
    (fun _ hi => (hu _ (hv hi)).1) (s := U.size) (K := 2) (by norm_num)
    (fun _ hi => U.size_pos (hu _ (hv hi)).1) (fun _ hi => (U.standard (hf _ (hv hi))).1)
  refine Rack.plan_split U.low (cap₁ := fun _ => 1/2000) (cap₂ := fun _ => 1/2000)
    ?_ ?_ (fun _ => by norm_num)
  · exact uniform (l := 1/100) (r := 1/50) (n := 70) (q := 9/1000) (rate := 1)
      (fun _ hi => hu _ (mem_filter.mp hi).1) (hc _ (filter_subset _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun _ _ => rfl) (fun _ hi => (mem_filter.mp hi).2) (fun _ => by norm_num)
  exact uniform (l := 1-3*κ) (r := 1-2*κ) (n := 70) (q := κ/2) (rate := 1)
    (fun _ hi => hu _ (mem_filter.mp hi).1) (hc _ (filter_subset _ _))
    (by norm_num [κ]) (by norm_num [κ]) (by norm_num [κ]) (by norm_num [κ])
    (by norm_num [κ]) (by norm_num) (fun _ _ => rfl)
    (fun _ hi => ⟨Q.a,(U.standard (hf _ (mem_filter.mp hi).1)).2.resolve_left
      (mem_filter.mp hi).2⟩) (fun _ => by norm_num [κ])

end Layout
end
end SAP.Quantitative.Owner
