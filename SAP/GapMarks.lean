/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.GapSolve
public import SAP.Benchmark

@[expose] public section

namespace SAP.Gap
open Finset Slit
variable {ι : Type} [DecidableEq ι] (P : Classes ι)
def central := P.M ∪ P.I

omit [DecidableEq ι] in
theorem no_mark {y : ι → ℝ} (hy : P.X.Fits P.s y) (hr : P.r < P.d)
    {i : ι} (hi : i ∈ P.M ∨ i ∈ P.I) : ¬(P.marks i).Nonempty := by
  rintro ⟨j,hj⟩
  rcases hi with h|h
  · obtain ⟨ht,hm⟩ := mem_filter.mp hj
    exact Classes.medium_separated hy hr h ht hm
  · exact (mem_filter.mp h).2 ⟨j,hj⟩

theorem central_rest : central P ⊆ P.rest := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact (mem_filter.mp h).1
  · exact (mem_filter.mp (mem_filter.mp h).1).1

theorem med_eq : med P.X P.d (central P) = P.M := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨central_rest P h,h'⟩
  · exact fun hi => mem_filter.mpr ⟨mem_union_left _ hi,(mem_filter.mp hi).2⟩

theorem tiny_eq : tiny P.X P.d (central P) = P.I := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact (mem_union.mp h).resolve_left (fun hm => h' (mem_filter.mp hm).2)
  · exact fun hi =>
      mem_filter.mpr ⟨mem_union_right _ hi,(mem_filter.mp (mem_filter.mp hi).1).2⟩

def clear (X : Instance ι) (H U : Finset ι) :=
  U.filter fun i => ¬(H.filter fun j => X.Meet i j).Nonempty

variable [Fintype ι]
theorem free {y : ι → ℝ} (hy : P.X.Fits P.s y) (hr : P.r < P.d) :
    central P ⊆ clear P.X P.H univ := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,no_mark P hy hr (mem_union.mp hi)⟩

end SAP.Gap

namespace SAP.Quantitative.Cutoff
open Finset Gap
variable {ι : Type} (X : Instance ι) (k : ℕ) (s : Finset ι)

theorem side_pos : 0 ≤ side X k := (trial k X.cap_pos).1.margin

theorem residual_bounds :
    (classes X k s).r ≤ side X k ∧ side X k < (classes X k s).d ∧
      2*side X k < X.capacity := by
  obtain ⟨p,_,_⟩ := trial k X.cap_pos
  have hh : σ ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by
    rw [cast_σ,Rat.cast_one]; exact sigma_lt_one.le)
  refine ⟨mul_le_of_le_one_left p.margin hh,?_,margin p⟩
  change band k*X.capacity < D k*X.capacity
  have h := mul_le_mul_of_nonneg_right (bands k) X.cap_pos.le
  linarith only [h,p.narrow,p.margin]

variable [Fintype ι] [DecidableEq ι] (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
def gapAnswers (H : Finset ι) :=
  Gap.outputs (trial k X.cap_pos).1 ids hn all (clear X H univ)

theorem gap_score (h : Retained X k s) {y : ι → ℝ} (hy : X.Fits s y) :
    let P := classes X k s
    ∃ b ∈ gapAnswers X k ids hn all P.H,
      (1-e)^2 * (X.value P.M/2 + X.value P.I) ≤ X.value b.tasks := by
  let P := classes X k s
  have hr : P.r < P.d := (residual_bounds X k s).1.trans_lt (residual_bounds X k s).2.1
  obtain ⟨hh,ht⟩ := hypotheses X k s h
  have sub : central P ⊆ s := (central_rest P).trans (filter_subset _ _)
  have so : Slit.tiny X (D k*X.capacity) (central P) ⊆ P.small :=
    filter_subset_filter _ (central_rest P)
  obtain ⟨b,hb,hv⟩ := score (trial k X.cap_pos).1 ids hn all _ (free P hy hr)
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
