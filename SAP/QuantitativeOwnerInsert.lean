/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerUniform

@[expose] public section

/-!
Inserting a new fractional reservation using all residual widths, clipped at zero.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
namespace Rack
variable {ι : Type} {X : Instance ι} {Z : Rack} {u : Finset ι}
    {opts opt₁ opt₂ : ι → Finset Z.Id} {credit credit₁ credit₂ : ι → ℚ}
    {cap cap₁ cap₂ : Z.Id → ℚ}

variable [DecidableEq ι] {i : ι} {y : ι → Z.Id → ℚ}

theorem Alloc.insert (h : Z.Alloc X u opts credit cap y)
    (hi : i ∉ u) (hc : 0 < credit i) (v : Finset ι) (hv : v ⊆ u)
    (hm : ∀ j ∈ u, X.Meet i j → ∀ p ∈ opts i, p ∈ opts j → j ∈ v)
    (hw : credit i*X.height i + ∑ j ∈ v, credit j*X.height j ≤
      ∑ p ∈ opts i, cap p * Z.width p) :
    Z.Plan X (insert i u) opts credit cap := by
  let w := fun p => max 0 (cap p * Z.width p - ∑ j ∈ v, y j p)
  have hn (p : Z.Id) : 0 ≤ w p := le_max_left _ _
  have amount : credit i*X.height i ≤ (opts i).sum w := by
    have hg : (∑ p ∈ opts i, ∑ j ∈ v, y j p) ≤ ∑ j ∈ v, credit j * X.height j := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [← h.row j (hv hj)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun p _ _ => h.positive _ (hv hj) _)
    apply le_trans (b := ∑ p ∈ opts i, (cap p * Z.width p - ∑ j ∈ v, y j p))
    · rw [sum_sub_distrib]
      exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hg).trans hw)
    exact sum_le_sum (fun p _ => le_max_right _ _)
  let a := Z.distribute (opts i) w (credit i*X.height i)
  let z := fun j => if j = i then a else y j
  have self : z i = a := ite_eq_left rfl
  have other (j : ι) (hj : j ∈ u) : z j = y j :=
    ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj))
  have hp := mul_pos hc (X.pos i)
  refine ⟨z,?_,?_,?_,?_⟩
  · intro j hj p
    rcases mem_insert.mp hj with rfl|hj
    · rw [self]; exact dist_pos hn hp.le
    rw [other _ hj]
    exact h.positive _ hj _
  · intro j hj p ht
    rcases mem_insert.mp hj with rfl|hj
    · rw [self] at ht
      exact dist_mem ht
    rw [other _ hj] at ht
    exact h.support _ hj _ ht
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [self]; exact dist_sum (hp.trans_le amount)
    rw [other _ hj]
    exact h.row _ hj
  intro s hs t ht p
  have hs' : s.erase i ⊆ u := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hs hj)).resolve_left hne
  have he : (∑ j ∈ s.erase i, z j p) = ∑ j ∈ s.erase i, y j p :=
    sum_congr rfl fun j hj => congrFun (other j (hs' hj)) p
  have hl := h.load _ hs' t (fun j hj => ht j (mem_of_mem_erase hj)) p
  by_cases hsi : i ∈ s
  · rw [← add_sum_erase _ _ hsi,he,self]
    rcases (show 0 ≤ a p from dist_pos hn hp.le).eq_or_lt with hzero|hpos
    · rw [← hzero,zero_add]; exact hl
    have hae : a p ≤ w p := dist_bound amount hn
    have hab := (le_max_iff.mp hae).resolve_left hpos.not_ge
    refine le_sub_iff_add_le.mp (hab.trans (sub_le_sub_left ?_ _))
    let g := fun j => 0 < y j p
    have sub : (s.erase i).filter g ⊆ v := by
      intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      have hh := ht j (mem_of_mem_erase hj)
      exact hm _ (hs' hj)
        ⟨(ht _ hsi).1.trans_lt hh.2,hh.1.trans_lt (ht _ hsi).2⟩
        p (dist_mem hpos) (h.support _ (hs' hj) p hp)
    have hsum : (∑ j ∈ (s.erase i).filter g, y j p) = ∑ j ∈ s.erase i, y j p :=
      sum_subset (filter_subset _ _) fun j hj hn => le_antisymm
        (le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hj,hh⟩)) (h.positive j (hs' hj) p)
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => h.positive j (hv hj) p)
  rw [erase_eq_of_notMem hsi] at he hl
  exact he.trans_le hl

end Rack
end
end SAP.Quantitative.Owner
