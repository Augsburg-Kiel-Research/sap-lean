/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimClasses

@[expose] public section

/-!
# Two common addresses at a time cut

Take the lower window limits of the tasks extending farthest to the
left and right. Every task has a minimum-slack slot at which one of
these extreme tasks is live. The whole window and the corresponding
common address lie inside an interval of that minimum length.
-/
namespace SAP.Quantitative.Trim
open Finset Rows
variable {ι : Type} {X : Instance ι} {a : Answer ι}
    {s : Finset ι} {y : ι → ℝ} {i j : ι} {t : ℚ}

theorem one_sum (v : Finset ι) (f : ι → ℚ) (z : ℚ) (hz : 0 ≤ z)
    (hu : ∀ i ∈ v, ∀ j ∈ v, i = j) (hf : ∀ i ∈ v, f i ≤ z) : v.sum f ≤ z := by
  classical
  by_cases hn : v.Nonempty
  · obtain ⟨i,hi⟩ := hn
    rw [eq_singleton_iff_unique_mem.mpr ⟨hi,fun _ hj => hu _ hj _ hi⟩,sum_singleton]
    exact hf _ hi
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]; exact hz

theorem span (ha : Flush X a) (hi : X.Active i t) (hj : X.Active j t) :
    upper X a j - lower X a i ≤ slack X a t := by
  let v := live X a t
  let p (k : ι) := a.addr k = 0
  have he : (∑ k ∈ v.filter p, X.height k) +
      (∑ k ∈ v.filter (fun k => ¬p k), X.height k) = v.sum X.height :=
    sum_filter_add_sum_filter_not _ _ _
  have unique (k : ι) (hk : k ∈ v) (q : ι) (hq : q ∈ v) (he : p k ↔ p q) : k = q := by
    obtain ⟨hk,ak⟩ := mem_filter.mp hk
    obtain ⟨hq,aq⟩ := mem_filter.mp hq
    by_contra ne
    rcases ha.distinct hk hq ne (X.meet_of_active ak aq) with ⟨hl,hu⟩|⟨hl,hu⟩
    · exact hu (he.mp hl)
    · exact hl (he.mpr hu)
  have hl : ∑ k ∈ v.filter p, X.height k ≤ lower X a i := by
    apply one_sum _ _ _ (limits _ _ _).1
    · intro k hk q hq
      obtain ⟨hk,hl⟩ := mem_filter.mp hk
      obtain ⟨hq,hr⟩ := mem_filter.mp hq
      exact unique _ hk _ hq (iff_of_true hl hr)
    · intro k hk
      obtain ⟨hk,hp⟩ := mem_filter.mp hk
      obtain ⟨hk,ak⟩ := mem_filter.mp hk
      exact le_max' _ _ (mem_insert_of_mem
        (mem_image_of_mem X.height (mem_filter.mpr ⟨hk,X.meet_of_active hi ak,hp⟩)))
  have hu : ∑ k ∈ v.filter (fun k => ¬p k), X.height k ≤ X.capacity - upper X a j := by
    apply one_sum _ _ _ (sub_nonneg.mpr (limits _ _ _).2)
    · intro k hk q hq
      obtain ⟨hk,hl⟩ := mem_filter.mp hk
      obtain ⟨hq,hr⟩ := mem_filter.mp hq
      exact unique _ hk _ hq (iff_of_false hl hr)
    · intro k hk
      obtain ⟨hk,hp⟩ := mem_filter.mp hk
      obtain ⟨hk,ak⟩ := mem_filter.mp hk
      have hh : upper X a j ≤ a.addr k := min'_le _ _ (mem_insert_of_mem
        (mem_image_of_mem a.addr (mem_filter.mpr ⟨hk,X.meet_of_active hj ak,hp⟩)))
      linarith only [hh,(ha.edges k hk).resolve_left hp]
  change _ ≤ X.capacity - v.sum X.height
  linarith only [he,hl,hu]

def Wide (X : Instance ι) (a : Answer ι) (p : ℚ) (i : ι) :=
  p - lower X a i ≤ width X a i ∧ upper X a i - p ≤ width X a i

theorem at_point (ha : Flush X a) (hj : X.Active j (witness X a i))
    (hl : lower X a j ≤ upper X a j) : Wide X a (lower X a j) i := by
  have hi := witness_active X a i
  have h₁ := span ha hi hj
  have h₂ := span ha hj hi
  rw [witness_eq] at h₁ h₂
  exact ⟨(sub_le_sub_right hl _).trans h₁,h₂⟩

theorem common (ha : Flush X a) (hs : s.Nonempty)
    (hy : Windows.InWindows X (lower X a) (upper X a) s y)
    (ht : ∀ i ∈ s, X.Active i t) :
    ∃ j ∈ s, ∃ k ∈ s, (∀ i ∈ s, X.start j ≤ X.start i ∧ X.stop i ≤ X.stop k) ∧
      ∀ i ∈ s, Wide X a (lower X a j) i ∨ Wide X a (lower X a k) i := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image s X.start hs
  obtain ⟨k,hk,hmax⟩ := exists_max_image s X.stop hs
  have hl (i : ι) (hi : i ∈ s) : lower X a i ≤ upper X a i := by
    obtain ⟨hb,hu⟩ := hy.range i hi
    exact Rat.cast_le (K := ℝ) |>.mp (by linarith only [hb,hu,X.height_pos i])
  refine ⟨j,hj,k,hk,fun i hi => ⟨hmin i hi,hmax i hi⟩,?_⟩
  intro i hi
  have hh := witness_active X a i
  rcases le_total (witness X a i) t with he|he
  · exact Or.inl (at_point ha ⟨(hmin i hi).trans hh.1,he.trans_lt (ht j hj).2⟩ (hl _ hj))
  · exact Or.inr (at_point ha ⟨(ht k hk).1.trans he,hh.2.trans_le (hmax i hi)⟩ (hl _ hk))

end SAP.Quantitative.Trim
