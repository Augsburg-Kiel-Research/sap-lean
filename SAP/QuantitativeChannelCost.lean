/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelService

@[expose] public section

/-!
# Lifting a slab guarantee to the low-tall comparison

The input to the remaining comparison is a search inside an
oriented zone of the height graph. No guesses of rows or of
trimming sets are required of the algorithm.
-/
namespace SAP.Quantitative
open Finset Tile Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {all : Finset ι}
    {a : Answer ι} {s : Finset ι} {y : ι → ℝ} {f : Trim.Scene.Search ι}

namespace Trim
open Time

theorem Slab.serves (hf : Slab X all f) (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hs : s ⊆ all) (hy : Windows.InWindows X (lower X a) (upper X a) s y) :
    Serves X a s (Trim.menu X all f) := by
  intro l hl r hr h u hu ht
  let V := (Trim.menu X all f).toFinset.filter fun t =>
    (course X).src t = node X a l ∧ (course X).dst t = node X a r
  obtain ⟨b,hb,h₁,h₂,hp⟩ := no_request ha hd hl hr h
  have hb' : b ∈ V := mem_filter.mpr ⟨List.mem_toFinset.mpr
    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hb)))),h₁,h₂⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image V (Tile.pay X) ⟨b,hb'⟩
  let G := Tile.pay X c - X.value (born X a.tasks l r)
  have hg : 0 ≤ G := sub_nonneg.mpr (hp.trans (hm b hb'))
  have cost' : cost X a u ≤ 86000*G := by
    by_cases hn : u.Nonempty
    · obtain ⟨t,ht⟩ := ht
      obtain ⟨j,hj,hmax⟩ := exists_max_image u X.start hn
      have ha' (i : ι) (hi : i ∈ u) : X.Active i (X.start j) :=
        ⟨hmax i hi,(ht _ hj).1.trans_lt (ht i hi).2⟩
      have hh : X.start j ∈ ends X :=
        mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
      have sub : u ⊆ s := hu.trans (filter_subset _ _)
      have hw : Windows.InWindows X (lower X a) (upper X a) u y :=
        ⟨hy.fits.restrict sub,fun _ hi => hy.range _ (sub hi)⟩
      have hg' := hf.opportunity ha hd hl hr h (hu.trans (filter_subset_filter _ hs))
        hw hh ha' hg (fun t ht hl hr => (hm _ (mem_filter.mpr
          ⟨List.mem_toFinset.mpr ht,hl,hr⟩)).trans_eq (add_sub_cancel _ _).symm)
      exact hg'.cost_le ha hw ha'
    · have he := (best_spec X a u).2.2 u (Subset.refl _) (by
        rw [not_nonempty_iff_eq_empty.mp hn]; exact thin_empty _ _)
      unfold cost
      linarith only [he,hg]
  obtain ⟨hc,hl',hr'⟩ := mem_filter.mp hc
  have hlc : c.l = l := congrArg Prod.fst hl'
  have hrc : c.r = r := congrArg Prod.fst hr'
  refine ⟨c,List.mem_toFinset.mp hc,hlc,hrc,?_,?_,?_⟩
  · conv_lhs => rw [← hlc]
    exact congrArg Prod.snd hl'
  · conv_lhs => rw [← hrc]
    exact congrArg Prod.snd hr'
  · unfold G at cost'
    linarith only [cost']

end Trim

namespace Cutoff
variable (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)
    {m : ℕ} (T : Cells.Schedule X m)

theorem low_slab (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (hf : Trim.Slab X (smallInput X k) f) :
    ∃ score, Covers X s (lowMenu X k T (Trim.menu X (smallInput X k) f) ++
      firstOutputs X k ids hi all) score ∧ 2+b < score := by
  have hs : middleSmall X k s y ⊆ (classes X k s).small := filter_subset _ _
  have sub := hs.trans (small_sub X k s)
  have he : middleSmall X k s y ⊆ s :=
    fun _ hi => (mem_filter.mp (mem_filter.mp (hs hi)).1).1
  have ha := row_flush X k s y hy
  have hd := disjoint_input X k s y
  have hw := comparison_windows ha hd sub (hy.restrict he)
    (fun i hi _ hj => row_separation X k s y hy (he hi) (mem_filter.mp hi).2 hj)
  exact low_surplus X k s y T _ h hy hp ids hi all hn hh (Trim.menu_sound _ _ _)
    (hf.serves ha hd.symm sub hw)

end Cutoff
end SAP.Quantitative
