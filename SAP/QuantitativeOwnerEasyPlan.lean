/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerOrdinaryPlan

@[expose] public section

/-!
Easy requests can receive a uniform positive credit while leaving space for all ordinary tasks.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {c : Paint} {u : Finset ι} {Z : Rack}

def shallow (Q : Data ι) (c : Paint) (i : ι) :=
  ∃ d, (basic Q c).Band i (Q.M (Q.selected c) i) (ε/4) ε d
def middle (Q : Data ι) (c : Paint) (i : ι) :=
  (basic Q c).Band i (Q.M (Q.selected c) i) (1/10) (1/5) Q.a

theorem easy_band (hi : i ∈ Q.easy c) : Q.shallow c i ∨ Q.middle c i ∨
    (basic Q c).Band i (Q.s i) (ε*κ/8) (ε*κ/4) (!Q.a) := by
  obtain ⟨hc,hn⟩ := mem_filter.mp hi
  have ha := (mem_filter.mp hc).1
  have hs := side_in ha
  have hl (d : Bool) (h : (basic Q c).Free i d (ε*Q.M (Q.selected c) i/4)
      (ε*Q.M (Q.selected c) i)) : Q.shallow c i := by
    refine ⟨d,(basic Q c).size_band hs (by norm_num [ε,β]) (by norm_num [ε,β]) ?_⟩
    rw [div_mul_eq_mul_div]
    exact h
  by_cases hh : ∃ j, Q.threatens (Q.selected c) i j
  · rcases clear_tall ha (c := c) (fun h => hn ⟨hh,h⟩) with h|⟨he,h⟩
    · exact .inl (hl _ h)
    have hu := Q.M_le (Q.selected c) i
    have hp := (boundsS hs).1
    unfold κ at he
    refine .inr (.inr ⟨?_,?_,?_,?_⟩)
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      exact h
    · change Q.M (Q.selected c) i/2^55 ≤ _
      unfold ε β κ
      linarith only [hu,hp]
    · change _ ≤ Q.M (Q.selected c) i
      unfold ε β κ
      linarith only [he,hp]
    change Q.M (Q.selected c) i ≤ _
    linarith only [hu,hp]
  rcases clear_explicit ha hh with h|h
  · exact .inl (hl _ h)
  refine .inr (.inl ((basic Q c).size_band hs (by norm_num) (by norm_num) ?_))
  rw [one_div_mul_eq_div,one_div_mul_eq_div]
  exact h

theorem easy_plan (L : Line Q.X) (hu : ∀ i ∈ u, (basic Q c).Good Z i)
    (hf : ∀ i ∈ u, i ∈ Q.easy c) :
    (basic Q c).Can Z u (fun _ => ε/7) (fun _ => 999/1000) := by
  have hc (v : Finset ι) (hv : v ⊆ u) := by_size L (u := v) (fun _ hi => (hu _ (hv hi)).1)
    (Q.sub c) (s := Q.M (Q.selected c)) (K := 1) (by norm_num)
    (fun _ hi => M_pos (hu _ (hv hi)).1 (Q.sub c)) (by simp)
  refine Rack.plan_split (Q.shallow c) (cap₁ := fun _ => 94/100) (cap₂ := fun _ => 3/100)
    ?_ ?_ (fun _ => by norm_num)
  · exact Layout.uniform (l := ε/4) (r := ε) (n := 140) (q := 74/100*ε) (rate := ε/7)
      (fun _ hi => hu _ (mem_filter.mp hi).1) (hc _ (filter_subset _ _))
      (by norm_num [ε,β]) (by norm_num [ε,β]) (by norm_num [ε,β]) (by norm_num [ε,β])
      (by norm_num [ε,β]) (by norm_num [ε,β]) (fun _ _ => rfl)
      (fun _ hi => (mem_filter.mp hi).2) (fun _ => by norm_num [ε,β])
  refine Rack.plan_split (Q.middle c) (cap₁ := fun _ => 2/100) (cap₂ := fun _ => 1/100)
    ?_ ?_ (fun _ => by norm_num)
  · exact Layout.uniform (l := 1/10) (r := 1/5) (n := 70) (q := 99/1000) (rate := ε/7)
      (fun _ hi => hu _ (mem_filter.mp (mem_filter.mp hi).1).1)
      (hc _ ((filter_subset _ _).trans (filter_subset _ _)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ε,β]) (fun _ _ => rfl)
      (fun _ hi => ⟨Q.a,(mem_filter.mp hi).2⟩) (fun _ => by norm_num [ε,β])
  have hg (v : Finset ι) (hv : v ⊆ u) := by_peak (u := v) (fun _ hi => (hu _ (hv hi)).1)
    (s := Q.s) (K := 1) (by norm_num) (fun _ hi => (boundsS (hu _ (hv hi)).1).1) (by simp)
  refine Layout.uniform (l := ε*κ/8) (r := ε*κ/4) (n := 70) (q := 1/2^34) (rate := ε/7)
    (fun _ hi => hu _ (mem_filter.mp (mem_filter.mp hi).1).1)
    (hg _ ((filter_subset _ _).trans (filter_subset _ _)))
    (by norm_num [ε,β,κ]) (by norm_num [ε,β,κ]) (by norm_num [ε,β,κ]) (by norm_num)
    (by norm_num [ε,β,κ]) (by norm_num [ε,β]) (fun _ _ => rfl) ?_
    (fun _ => by norm_num [ε,β])
  intro i hi
  obtain ⟨hi,hm⟩ := mem_filter.mp hi
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  exact ⟨_,((easy_band (hf i hi)).resolve_left hs).resolve_left hm⟩

end Data
end
end SAP.Quantitative.Owner
