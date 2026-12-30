/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimRate

@[expose] public section

/-!
# Summing the trimmed width classes of one orientation

In a zone measured from a common point, the far endpoint is
bounded by the lifetime minimum. The sum of all dyadic starts at
most a given minimum is less than twice that minimum.
-/
namespace SAP.Quantitative.Trim
open Finset Rows Tiny

theorem geometric (s : Finset ℤ) (k : ℤ) (h : ∀ i ∈ s, i ≤ k) :
    ∑ i ∈ s, pow2 i ≤ 2*pow2 k := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let n := s.max' hn
      have hm := s.max'_mem hn
      have hw : ∀ i ∈ s.erase n, i ≤ n-1 := by
        intro i hi
        obtain ⟨hi,hs⟩ := mem_erase.mp hi
        have hu : i ≤ n := le_max' _ _ hs
        omega
      have hb := ih _ (erase_ssubset hm) _ hw
      rw [← Tiny.succ,sub_add_cancel] at hb
      rw [← add_sum_erase _ pow2 hm]
      have hh := Tiny.mono.monotone (h n hm)
      change pow2 n + ∑ i ∈ s.erase n, pow2 i ≤ _
      linarith only [hb,hh]
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      exact mul_nonneg (by norm_num) (Tiny.positive _).le

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (s : Finset ι) (R : ι → ℚ)

def scale (i : ι) := level (R i)
def part (n : ℤ) := s.filter (fun i => scale R i = n)
def quota (n : ℤ) := pow2 n / 3712

def retain :=
  (s.image (scale R)).biUnion fun n => keep X (part s R n) (quota n)

def proceeds := ∑ n ∈ s.image (scale R), revenue X (part s R n)


theorem retained {i : ι} : i ∈ retain X s R ↔
    i ∈ keep X (part s R (scale R i)) (quota (scale R i)) := by
  constructor
  · intro hi
    obtain ⟨n,_,hm⟩ := mem_biUnion.mp hi
    rw [(mem_filter.mp (mem_filter.mp hm).1).2]
    exact hm
  · intro hi
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_filter.mp (mem_filter.mp hi).1).1,hi⟩

theorem retain_sub : retain X s R ⊆ s :=
  fun _ hi => (mem_filter.mp (mem_filter.mp ((retained _ _ _).mp hi)).1).1

theorem retain_cost (hw : ∀ n, ∑ i ∈ part s R n, X.height i ≤ 2*pow2 n) :
    X.value s - X.value (retain X s R) ≤ 14*proceeds X s R := by
  have he : X.value s = ∑ n ∈ s.image (scale R), X.value (part s R n) :=
    (sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem (scale R) hi) X.profit).symm
  have hd : (↑(s.image (scale R)) : Set ℤ).PairwiseDisjoint
      (fun n => keep X (part s R n) (quota n)) := by
    intro n _ m _ ne
    exact disjoint_left.mpr fun _ hi hj => ne
      (((mem_filter.mp (mem_filter.mp hi).1).2).symm.trans (mem_filter.mp (mem_filter.mp hj).1).2)
  rw [he,retain,Instance.value,sum_biUnion hd,← sum_sub_distrib,proceeds,mul_sum]
  apply sum_le_sum
  intro n _
  apply kept_cost X (part s R n) (show 0 < quota n from div_pos (Tiny.positive _) (by norm_num))
  unfold quota
  linarith only [hw n,Tiny.positive n]

theorem retain_load (a : Answer ι) (hr : ∀ i ∈ s, 0 < R i ∧ R i ≤ width X a i)
    (t z : ℚ) (hz : 0 < z) :
    ∑ i ∈ (retain X s R).filter (counts X a t z), X.height i ≤ z/1856 := by
  let u := (retain X s R).filter (counts X a t z)
  have he (n : ℤ) (hn : n ∈ u.image (scale R)) : n ≤ level z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hu,_,hb⟩ := mem_filter.mp hi
    have hh := hr _ (retain_sub X s R hu)
    exact Path.Sweep.level_le hh.1 (hh.2.trans hb)
  have hg := geometric _ _ he
  have ht := (sum_fiberwise_of_maps_to (s := u)
    (fun _ hi => mem_image_of_mem (scale R) hi) X.height).symm
  change ∑ i ∈ u, X.height i ≤ _
  rw [ht]
  apply le_trans (b := ∑ n ∈ u.image (scale R), quota n)
  · apply sum_le_sum
    intro n _
    have hs : u.filter (fun i => scale R i = n) ⊆ keep X (part s R n) (quota n) := by
      intro i hi
      obtain ⟨hi',rfl⟩ := mem_filter.mp hi
      exact (retained _ _ _).mp (mem_filter.mp hi').1
    exact (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (X.pos j).le)).trans
      (kept_size X _ (div_pos (Tiny.positive n) (by norm_num)))
  · simp only [quota,div_eq_mul_inv,← sum_mul]
    linarith only [hg,(Tiny.bracket hz).1]

end SAP.Quantitative.Trim
