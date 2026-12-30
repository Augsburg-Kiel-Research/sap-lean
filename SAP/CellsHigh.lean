/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionSize

@[expose] public section

/-!
# The exceptional sets before transport

One common output list provides the full-height score and all three
position scores. When none wins, every remaining neighbor is long
enough and starts close to its edge. -/
namespace SAP.Quantitative.Cutoff
open Finset Position

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

def highOutputs := secondOutputs X k ids hn all ++ tests X k ids hn all

theorem high_length : (highOutputs X k ids hn all).length = 8013*n := by
  rw [highOutputs,List.length_append,second_length,tests_length]
  omega

theorem high_valid (a : Answer ι) (ha : a ∈ highOutputs X k ids hn all) : X.Valid a :=
  (List.mem_append.mp ha).elim (second_valid X k ids hn all a) (tests_valid X k ids hn all a)

variable (s : Finset ι) (h : Retained X k s) {y : ι → ℝ} (hy : X.Fits s y)
    {D : ι → Bool} (hs : Sides (classes X k s) y D)

include h hy hs in
theorem high_scores (hp : 0 < X.value s) :
    let P := classes X k s
    let cover := Covers X s (highOutputs X k ids hn all)
    cover ((P.mass hp).A + full P) ∧ cover ((P.mass hp).B + short P - 18*(b/1024)) ∧
    cover ((P.mass hp).B + share X s (awayNames P y D)/(2*4004)) ∧
    ∀ edge, cover ((P.mass hp).B + share X s (extraNames P y D edge)/2) := by
  obtain ⟨a,ha,ha'⟩ := full_score X k ids hn all s h ⟨y,hy⟩ hp
  obtain ⟨c,hc,hc'⟩ := short_score X k ids hn all s h ⟨y,hy⟩ hp
  obtain ⟨d,hd,hd'⟩ := away_score X k ids hn all s h hy hs hp
  refine ⟨⟨a,List.mem_append_left _ ha,ha'⟩,⟨c,List.mem_append_left _ hc,?_⟩,
    ⟨d,List.mem_append_right _ hd,hd'⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (sub_le_sub (sub_le_self _ (by norm_num [b] : 0 ≤ 18*(b/1024))) le_rfl)
      (Rat.cast_pos.mpr hp).le).trans hc'
  · intro edge
    obtain ⟨u,hu,hu'⟩ := extra_score X k ids hn all s h hy hs hp edge
    exact ⟨u,List.mem_append_right _ hu,hu'⟩

omit [Fintype ι] [DecidableEq ι] in
theorem front {P : Classes ι} {i : ι} {y : ι → ℝ} {D : ι → Bool}
    (hi : i ∈ P.J) (ht : i ∉ shortNames P) (ha : i ∉ awayNames P y D) :
    shortCutoff*P.room i ≤ P.X.height i ∧
      Tiny.inward P.X y (D i) i < (unit 4000:ℝ)*P.room i := by
  have hh : shortCutoff*P.room i ≤ P.X.height i :=
    le_of_not_gt fun h => ht (mem_filter.mpr ⟨hi,h⟩)
  exact ⟨hh,lt_of_not_ge fun h => ha (mem_filter.mpr ⟨hi,hh,h⟩)⟩

include h hy hs in
theorem high_bounds (hp : 0 < X.value s) (hnr : ((classes X k s).mass hp).Near)
    (low : ∀ t, Covers X s (highOutputs X k ids hn all) t → t ≤ 2+b) :
    let P := classes X k s
    full P ≤ 3*b ∧ short P ≤ 3*b ∧ share X s (awayNames P y D) ≤ 6*4004*b ∧
      (∀ edge, share X s (extraNames P y D edge) ≤ 6*b) ∧
      share X s (shortNames P ∪ awayNames P y D) ≤ (3+6*4004)*b := by
  let P := classes X k s
  have left (t) (ht : Covers X s (secondOutputs X k ids hn all) t) : t ≤ 2+b := by
    obtain ⟨a,ha,ha'⟩ := ht
    exact low _ ⟨a,List.mem_append_left _ ha,ha'⟩
  have right (t) (ht : Covers X s (tests X k ids hn all) t) : t ≤ 2+b := by
    obtain ⟨a,ha,ha'⟩ := ht
    exact low _ ⟨a,List.mem_append_right _ ha,ha'⟩
  have hu := short_bound X k ids hn all s h ⟨y,hy⟩ hp hnr left
  obtain ⟨hv,he⟩ := position_bounds X k ids hn all s h hy hs hp hnr right
  refine ⟨full_bound X k ids hn all s h ⟨y,hy⟩ hp hnr left,hu,hv,he,?_⟩
  have hd : Disjoint (shortNames P) (awayNames P y D) :=
    disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.1
  have hv' : X.value (shortNames P ∪ awayNames P y D) =
      X.value (shortNames P) + X.value (awayNames P y D) := sum_union hd
  change share X s (shortNames P ∪ awayNames P y D) ≤ _
  rw [share,hv',Rat.cast_add,mul_add,add_div,add_mul]
  exact add_le_add hu hv

end SAP.Quantitative.Cutoff
