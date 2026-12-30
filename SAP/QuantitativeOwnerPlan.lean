/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerRack

@[expose] public section

/-!
Fractional reservations use actual lengths until conversion to cell fractions. Plans can be combined by adding their separate capacity bounds.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
namespace Rack
variable {ι : Type}

structure Alloc (Z : Rack) (X : Instance ι) (u : Finset ι)
    (opts : ι → Finset Z.Id) (credit : ι → ℚ) (cap : Z.Id → ℚ)
    (y : ι → Z.Id → ℚ) : Prop where
  positive : ∀ i ∈ u, ∀ p, 0 ≤ y i p
  support : ∀ i ∈ u, ∀ p, 0 < y i p → p ∈ opts i
  row : ∀ i ∈ u, ∑ p, y i p = credit i * X.height i
  load : ∀ (v : Finset ι), v ⊆ u → ∀ t, (∀ i ∈ v, X.Active i t) →
    ∀ p, ∑ i ∈ v, y i p ≤ cap p * Z.width p

def Plan (Z : Rack) (X : Instance ι) (u : Finset ι)
    (opts : ι → Finset Z.Id) (credit : ι → ℚ) (cap : Z.Id → ℚ) :=
  ∃ y, Z.Alloc X u opts credit cap y

variable {X : Instance ι} {Z : Rack} {u : Finset ι}
    {opts opt₁ opt₂ : ι → Finset Z.Id} {credit credit₁ credit₂ : ι → ℚ}
    {cap cap₁ cap₂ : Z.Id → ℚ}

theorem Plan.relax (h : Z.Plan X u opts credit cap)
    (ho : ∀ i ∈ u, opts i ⊆ opt₁ i) (he : ∀ i ∈ u, credit i = credit₁ i)
    (hc : ∀ p, cap p ≤ cap₁ p) :
    Z.Plan X u opt₁ credit₁ cap₁ := by
  obtain ⟨y,hy⟩ := h
  exact ⟨y,hy.positive,fun i hi p hp => ho i hi (hy.support i hi p hp),
    fun i hi => (hy.row i hi).trans (congrArg (· * X.height i) (he i hi)),
    fun v hv t ht p => (hy.load v hv t ht p).trans
      (mul_le_mul_of_nonneg_right (hc p) (Z.width_pos p).le)⟩

theorem Plan.raise (h : Z.Plan X u opts credit cap) (hc : ∀ p, cap p ≤ cap₁ p) :
    Z.Plan X u opts credit cap₁ := h.relax (fun _ _ => Subset.refl _) (fun _ _ => rfl) hc

theorem plan_split (P : ι → Prop) (h₁ : Z.Plan X (u.filter P) opts credit cap₁)
    (h₂ : Z.Plan X (u.filter fun i => ¬P i) opts credit cap₂)
    (hc : ∀ p, cap₁ p + cap₂ p ≤ cap p) : Z.Plan X u opts credit cap := by
  obtain ⟨y,hy⟩ := h₁
  obtain ⟨z,hz⟩ := h₂
  let x := fun i p => if P i then y i p else z i p
  refine ⟨x,?_,?_,?_,?_⟩
  · intro i hi p
    unfold x
    split
    · exact hy.positive i (mem_filter.mpr ⟨hi,by assumption⟩) p
    exact hz.positive i (mem_filter.mpr ⟨hi,by assumption⟩) p
  · intro i hi p hp
    unfold x at hp
    split at hp
    · exact hy.support i (mem_filter.mpr ⟨hi,by assumption⟩) p hp
    exact hz.support i (mem_filter.mpr ⟨hi,by assumption⟩) p hp
  · intro i hi
    by_cases h : P i
    · simpa only [x,ite_eq_left h] using hy.row i (mem_filter.mpr ⟨hi,h⟩)
    simpa only [x,ite_eq_right h] using hz.row i (mem_filter.mpr ⟨hi,h⟩)
  intro v hv t ht p
  have a := hy.load (v.filter P) (filter_subset_filter P hv) t
    (fun _ hi => ht _ (mem_filter.mp hi).1) p
  have b := hz.load (v.filter fun i => ¬P i) (filter_subset_filter _ hv) t
    (fun _ hi => ht _ (mem_filter.mp hi).1) p
  change (∑ i ∈ v, if P i then y i p else z i p) ≤ _
  rw [← sum_filter_add_sum_filter_not v P]
  refine le_trans (add_le_add ?_ ?_) ((add_le_add a b).trans ?_)
  · exact sum_le_sum (fun _ hi => (ite_eq_left (mem_filter.mp hi).2).le)
  · exact sum_le_sum (fun _ hi => (ite_eq_right (mem_filter.mp hi).2).le)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hc p) (Z.width_pos p).le

end Rack
end
end SAP.Quantitative.Owner
