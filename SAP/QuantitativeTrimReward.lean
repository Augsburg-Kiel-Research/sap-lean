/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimSector

@[expose] public section

/-!
# The local reward required for trimming

The comparison needs a single bound on the profit of a crossing
task and on two scores in any one of the four oriented zones.
-/
namespace SAP.Quantitative.Trim
open Finset Rows
variable {ι : Type} (X : Instance ι) (a : Answer ι) (y : ι → ℝ)
    (s : Finset ι) (G : ℚ)

structure Opportunity : Prop where
  nonneg : 0 ≤ G
  single : ∀ i ∈ s, X.profit i ≤ G
  returns : ∀ j ∈ s, ∀ k ∈ s, (∀ i ∈ s, X.start j ≤ X.start i ∧ X.stop i ≤ X.stop k) →
    let p := min (lower X a j) (lower X a k)
    let q := max (lower X a j) (lower X a k)
    ∀ d v, v ⊆ s → (∀ i ∈ v, Zone.In X a y p q d i) →
      Returns X v (fun i => Zone.reach X a p q i d) G

variable {X a y s G} {t : ℚ}

theorem Opportunity.cost_le (hg : Opportunity X a y s G) (ha : Flush X a)
    (hy : Windows.InWindows X (lower X a) (upper X a) s y)
    (ht : ∀ i ∈ s, X.Active i t) : cost X a s ≤ 86000*G := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj,k,hk,he,hw⟩ := common ha hn hy ht
    let p := min (lower X a j) (lower X a k)
    let q := max (lower X a j) (lower X a k)
    have wide (i : ι) (hi : i ∈ s) : Wide X a p i ∨ Wide X a q i := by
      unfold p q
      rcases le_total (lower X a j) (lower X a k) with h|h
      · rw [min_eq_left h,max_eq_right h]; exact hw _ hi
      · rw [min_eq_right h,max_eq_left h]; exact (hw _ hi).symm
    let v (d : Zone) := s.filter (Zone.In X a y p q d)
    have sub (d : Zone) : v d ⊆ s := filter_subset _ _
    have hs (d : Zone) : ∃ u, Sector X a (v d) u G := by
      have hv : Windows.InWindows X (lower X a) (upper X a) (v d) y :=
        ⟨hy.fits.restrict (sub d),fun _ hi => hy.range _ (sub _ hi)⟩
      have h (i : ι) (hi : i ∈ v d) := (mem_filter.mp hi).2
      exact sector hv (fun i hi => ht _ (sub _ hi)) h (hg.returns j hj k hk he d _ (sub d) h)
    choose u hu using hs
    refine combine hu sub ?_ hg.nonneg
    let b (z : ℚ) := s.filter (Cross X y z)
    have cb (z : ℚ) : X.value (b z) ≤ G := by
      refine one_sum _ _ _ hg.nonneg ?_ (fun _ hi => hg.single _ (mem_filter.mp hi).1)
      intro i hi k hk
      obtain ⟨hi,hl,hr⟩ := mem_filter.mp hi
      obtain ⟨hk,hl',hr'⟩ := mem_filter.mp hk
      by_contra ne
      rcases hy.fits.sep _ hi _ hk ne (X.meet_of_active (ht _ hi) (ht _ hk)) with h|h
      · exact (hr.trans_le h).not_ge hl'.le
      · exact (hr'.trans_le h).not_ge hl.le
    have hc : s ⊆ zones.biUnion v ∪ (b p ∪ b q) := by
      intro i hi
      by_cases hp : Cross X y p i
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hp⟩))
      by_cases hq : Cross X y q i
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,hq⟩))
      obtain ⟨d,hd⟩ := Zone.assign min_le_max hp hq (wide _ hi)
      exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_zones d,mem_filter.mpr ⟨hi,hd⟩⟩)
    have h₁ : X.value s ≤ X.value (zones.biUnion v) + X.value (b p ∪ b q) :=
      (X.value_mono hc).trans (sum_union_bound _ _ _ X.profit_nonneg)
    have h₂ : X.value (b p ∪ b q) ≤ X.value (b p) + X.value (b q) :=
      sum_union_bound _ _ _ X.profit_nonneg
    linarith only [h₁,h₂,cb p,cb q]
  · have hh := (best_spec X a s).2.2 s (Subset.refl _) (by
      rw [not_nonempty_iff_eq_empty.mp hn]; exact thin_empty _ _)
    unfold cost
    linarith only [hh,hg.nonneg]

end SAP.Quantitative.Trim
