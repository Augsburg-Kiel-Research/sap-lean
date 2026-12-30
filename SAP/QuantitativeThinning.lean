/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeColoring

@[expose] public section

/-!
# Thinning an ordered sequence with arbitrary profits

The proof sums the threshold inequalities for the two colors using finite
differences of heights. There is no assumption on the number of scales or
on the ratio of the maximum to the minimum height.
-/
namespace SAP.Quantitative.Thinning

open Finset

variable {ι : Type} [LinearOrder ι] (w : ι → ℚ) (s : Finset ι)

def excess (x : ℚ) := ∑ i ∈ s, max (w i - x) 0

def remaining (x : ℚ) := s.filter (fun i => x < w i)

omit [LinearOrder ι] in
theorem lower_step {x y : ℚ} (h : x ≤ y) :
    excess w s y + ((above s w y).card : ℚ) * (y-x) ≤ excess w s x := by
  unfold excess above
  rw [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next hi =>
    rw [max_eq_left (sub_nonneg.mpr hi),max_eq_left (sub_nonneg.mpr (h.trans hi))]
    linarith
  next =>
    rw [add_zero]
    exact max_le_max (by linarith) le_rfl

omit [LinearOrder ι] in
theorem upper_step {x y : ℚ} (h : x ≤ y) (hy : ∀ i ∈ remaining w s x, y ≤ w i) :
    excess w s x ≤ excess w s y + ((above s w y).card : ℚ) * (y-x) := by
  unfold excess above
  rw [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases hu : y ≤ w i
  · rw [ite_eq_left hu,max_eq_left (sub_nonneg.mpr hu),max_eq_left (sub_nonneg.mpr (h.trans hu))]
    linarith
  · have hh : w i ≤ x := le_of_not_gt (fun hm => hu (hy i (mem_filter.mpr ⟨hi,hm⟩)))
    rw [ite_eq_right hu,max_eq_right (sub_nonpos.mpr hh),add_zero]
    exact le_max_right _ _

omit [LinearOrder ι] in
theorem no_excess {x : ℚ} (h : ¬ (remaining w s x).Nonempty) : excess w s x = 0 := by
  apply sum_eq_zero
  intro i hi
  have hh : w i ≤ x := le_of_not_gt (fun hu => h ⟨i,mem_filter.mpr ⟨hi,hu⟩⟩)
  exact max_eq_right (sub_nonpos.mpr hh)

variable (d : Finset ι)

omit [LinearOrder ι] in
theorem excess_bound (h : ∀ v, (above s w v).card ≤ 3*(above d w v).card)
    (n : ℕ) {x : ℚ} (hn : (remaining w s x).card ≤ n) :
    excess w s x ≤ 3 * excess w d x := by
  have h0 (a : ℚ) : 0 ≤ 3 * excess w d a :=
    mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => le_max_right _ _))
  induction n generalizing x with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [no_excess w s (not_nonempty_iff_eq_empty.mpr he)]
    exact h0 _
  | succ n ih =>
    by_cases hn' : (remaining w s x).Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image _ w hn'
      have hl := (mem_filter.mp hi).2
      have sub : remaining w s (w i) ⊆ remaining w s x := by
        intro j hj
        obtain ⟨hj,hj'⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,hl.trans hj'⟩
      have hlt : remaining w s (w i) ⊂ remaining w s x :=
        (ssubset_iff_of_subset sub).mpr ⟨i,hi,fun hh => lt_irrefl _ (mem_filter.mp hh).2⟩
      have hg := ih (Nat.le_of_lt_succ ((card_lt_card hlt).trans_le hn))
      have hc : ((above s w (w i)).card : ℚ) ≤ 3*(above d w (w i)).card := by
        exact_mod_cast h (w i)
      have hm := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hl.le)
      linarith only [hg,hm,upper_step w s hl.le hmin,lower_step w d hl.le]
    · rw [no_excess w s hn']
      exact h0 _

omit [LinearOrder ι] in
theorem weighted (h : ∀ v, (above s w v).card ≤ 3*(above d w v).card)
    (hs : ∀ i ∈ s, 0 ≤ w i) (hd : ∀ i ∈ d, 0 ≤ w i) :
    ∑ i ∈ s, w i ≤ 3 * ∑ i ∈ d, w i := by
  have hzero (u : Finset ι) (hu : ∀ i ∈ u, 0 ≤ w i) : excess w u 0 = ∑ i ∈ u, w i := by
    refine sum_congr rfl ?_
    intro i hi
    rw [sub_zero,max_eq_left (hu i hi)]
  rw [← hzero s hs,← hzero d hd]
  exact excess_bound w s d h _ le_rfl

/-- An arbitrary tie breaking among the largest entries suffices. -/
structure Largest (n : ℕ) (u : Finset ι) : Prop where
  subset : u ⊆ s
  card : u.card = min n s.card
  order : ∀ i ∈ u, ∀ j ∈ s \ u, w j ≤ w i

theorem largest_exists (n : ℕ) : ∃ u, Largest w s n u := by
  induction n generalizing s with
  | zero => exact ⟨∅,by constructor <;> simp⟩
  | succ n ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image s w hs
      obtain ⟨u,h⟩ := ih (s.erase i)
      have hn : i ∉ u := fun h' => notMem_erase i s (h.subset h')
      refine ⟨insert i u,insert_subset_iff.mpr ⟨hi,h.subset.trans (erase_subset _ _)⟩,?_,?_⟩
      · rw [card_insert_of_notMem hn,h.card,card_erase_of_mem hi]
        have := card_pos.mpr hs
        omega
      · intro j hj k hk
        obtain ⟨hk0,hnk⟩ := mem_sdiff.mp hk
        rw [mem_insert,not_or] at hnk
        rcases mem_insert.mp hj with rfl | hj'
        · exact hmax k hk0
        · exact h.order j hj' k (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnk.1,hk0⟩,hnk.2⟩)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅,by constructor <;> simp⟩

theorem Largest.trim {u : Finset ι} {n : ℕ} (h : Largest w s n u) (hn : 3 ≤ n)
    (hc : ∀ v, (above s w v).card ≤ 3*(above d w v).card + 3) :
    ∀ v, (above (s \ u) w v).card ≤ 3*(above d w v).card := by
  intro v
  by_cases he : (above (s \ u) w v).Nonempty
  · obtain ⟨j,hj⟩ := he
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hu : u ⊆ above s w v := by
      intro i hi
      exact mem_filter.mpr ⟨h.subset hi,hj'.trans (h.order i hi j hj)⟩
    have hlt : u.card < s.card := card_lt_card
      ((ssubset_iff_of_subset h.subset).mpr ⟨j,mem_sdiff.mp hj⟩)
    have hsize := h.card
    have heq : above (s \ u) w v = above s w v \ u := by
      ext i
      simp only [above,mem_filter,mem_sdiff]
      exact ⟨fun ht => ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩,fun ht => ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩⟩
    rw [heq]
    have := card_sdiff_add_card_eq_card hu
    have := hc v
    omega
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

theorem choose_color (c : Finset ι) (profit : ι → ℚ) :
    ∃ z : ℕ, (∑ i ∈ s, profit i) ≤ 2 * ∑ i ∈ s with rank c i % 2 = z, profit i := by
  have he := sum_filter_add_sum_filter_not s (fun i => rank c i % 2 = 0) profit
  have h : s.filter (fun i => ¬rank c i % 2 = 0) = s.filter (fun i => rank c i % 2 = 1) := by
    ext i
    rw [mem_filter,mem_filter]
    exact and_congr_right (fun _ => by omega)
  rw [h] at he
  by_cases h0 : (∑ i ∈ s, profit i) ≤ 2 * ∑ i ∈ s with rank c i % 2 = 0, profit i
  · exact ⟨0,h0⟩
  · exact ⟨1,by linarith only [he,h0]⟩

/-- The order on labels is their order in the comparison. Every block
admits the same factor-three bound for each choice of the top entries. -/
def Slack (kept : Finset ι) : Prop :=
  ∀ (a b : ι) (n : ℕ), 3 ≤ n → ∀ u, Largest w (block kept a b) n u →
    ∑ i ∈ block kept a b \ u, w i ≤ 3 * ∑ i ∈ block (s \ kept) a b, w i

theorem thin (profit : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ kept ⊆ s, (∑ i ∈ s, profit i) ≤ 2 * (∑ i ∈ kept, profit i) ∧ Slack w s kept := by
  obtain ⟨c,hc⟩ := coloring s w
  obtain ⟨z,hz⟩ := choose_color s c profit
  let kept := s.filter (fun i => rank c i % 2 = z)
  have hsub : kept ⊆ s := filter_subset _ _
  refine ⟨kept,hsub,hz,?_⟩
  intro a b n hn u hu
  have hcnt : ∀ v, (above (block kept a b) w v).card ≤
      3 * (above (block (s \ kept) a b) w v).card + 3 := by
    intro v
    have hl : above (block kept a b) w v =
        (block (above s w v) a b).filter (fun i => rank c i % 2 = z) := by
      ext i
      simp only [above,block,kept,mem_filter]
      tauto
    have hr : above (block (s \ kept) a b) w v =
        (block (above s w v) a b).filter (fun i => rank c i % 2 ≠ z) := by
      ext i
      simp only [above,block,kept,mem_filter,mem_sdiff,ne_eq]
      tauto
    rw [hl,hr]
    exact hc a b v z
  apply weighted w _ _ (hu.trim _ _ _ hn hcnt)
  · intro i hi
    exact hw i (hsub (mem_filter.mp (mem_sdiff.mp hi).1).1)
  · intro i hi
    exact hw i (mem_sdiff.mp (mem_filter.mp hi).1).1

/-- The six-largest formulation used by the rounded schedule summaries. -/
theorem six (profit : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ kept ⊆ s, (∑ i ∈ s, profit i) ≤ 2 * (∑ i ∈ kept, profit i) ∧
      ∀ a b, ∃ u, Largest w (block kept a b) 6 u ∧
        ∑ i ∈ block kept a b \ u, w i ≤ 6 * ∑ i ∈ block (s \ kept) a b, w i := by
  obtain ⟨kept,hk,hp,hs⟩ := thin w s profit hw
  refine ⟨kept,hk,hp,fun a b => ?_⟩
  obtain ⟨u,hu⟩ := largest_exists w (block kept a b) 6
  refine ⟨u,hu,(hs a b 6 (by decide) u hu).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun i hi =>
    hw i (mem_sdiff.mp (mem_filter.mp hi).1).1)

end SAP.Quantitative.Thinning
