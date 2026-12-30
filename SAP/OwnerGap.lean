/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.GapMarks

@[expose] public section


/-! Removing tall tasks can only increase the set of labels available in
the central gaps. Use the original medium and isolated tasks as a benchmark. -/
namespace SAP.Quantitative.Cutoff
open Finset Gap
variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ) (s : Finset ι)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
theorem gap_subset_score {H : Finset ι} (hH : H ⊆ (classes X k s).H)
    (h : Retained X k s) {y : ι → ℝ} (hy : X.Fits s y) :
    let P := classes X k s
    ∃ b ∈ gapAnswers X k ids hn all H,
      (1-e)^2 * (X.value P.M/2 + X.value P.I) ≤ X.value b.tasks := by
  let P := classes X k s
  have hr : P.r < P.d := (residual_bounds X k s).1.trans_lt (residual_bounds X k s).2.1
  obtain ⟨hh,ht⟩ := hypotheses X k s h
  have sub : central P ⊆ s := (central_rest P).trans (filter_subset _ _)
  have so : Slit.tiny X (D k*X.capacity) (central P) ⊆ P.small :=
    filter_subset_filter _ (central_rest P)
  have free' : central P ⊆ clear X H univ := by
    intro i hi
    have hc := (mem_filter.mp (free P hy hr hi)).2
    exact mem_filter.mpr ⟨mem_univ _,fun hv => hc (hv.mono (filter_subset_filter _ hH))⟩
  obtain ⟨b,hb,hv⟩ := score (trial k X.cap_pos).1 ids hn all _ free'
    (hy.restrict sub) (fun i hi => hh i (central_rest P hi)) (fun i hi => ht i (so hi))
  refine ⟨b,hb,?_⟩
  change (1-12*η)*(P.X.value (Slit.med P.X P.d (central P))/2 +
    (1-e)*P.X.value (Slit.tiny P.X P.d (central P))) ≤ P.X.value b.tasks at hv
  rw [med_eq,tiny_eq] at hv
  change (1-e)^2*(P.X.value P.M/2+P.X.value P.I) ≤ P.X.value b.tasks
  have h₁ : (1-e)^2 ≤ 1-12*η := by norm_num [η,e,n]
  have h₂ : (1-e)^2 ≤ (1-12*η)*(1-e) := by norm_num [η,e,n]
  linarith only [hv,mul_le_mul_of_nonneg_right h₁ (P.X.value_nonneg P.M),
    mul_le_mul_of_nonneg_right h₂ (P.X.value_nonneg P.I)]

end SAP.Quantitative.Cutoff
