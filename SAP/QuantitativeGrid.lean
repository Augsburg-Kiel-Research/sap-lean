/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeThinning

@[expose] public section

/-!
# Polynomial lists of rounded sums for the common-cut problem

We keep three summands exactly. For the other summands use a mesh equal
to their maximum divided by six times the task count. Add one mesh unit
per member of the block. The mesh cannot decrease as the block grows,
so the accumulated rounding error is monotone. In particular extending
the block by a task advances its rounded completion by at least the new
height. Only a quadratic range of mesh indices is needed.
-/
namespace SAP.Quantitative.Thinning

open Finset

variable {ι : Type} [LinearOrder ι] (w : ι → ℚ) (s : Finset ι)

def exactSums (h : Finset ℚ) : ℕ → Finset ℚ
  | 0 => {0}
  | n+1 => (h ×ˢ exactSums h n).image (fun z => z.1 + z.2)

theorem exact_card (h : Finset ℚ) (n : ℕ) : (exactSums h n).card ≤ h.card ^ n := by
  induction n with
  | zero => simp [exactSums]
  | succ n ih =>
    rw [exactSums,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

theorem exact_mem (u : Finset ι) (n : ℕ) (hu : u ⊆ s) (hn : u.card ≤ n) :
    (∑ i ∈ u, w i) ∈ exactSums (insert 0 (s.image w)) n := by
  induction n generalizing u with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)]
    simp [exactSums]
  | succ n ih =>
    rw [exactSums]
    by_cases h : u.Nonempty
    · obtain ⟨i,hi⟩ := h
      have h' := ih (u.erase i) ((erase_subset _ _).trans hu)
        (Nat.le_of_lt_succ ((card_erase_lt_of_mem hi).trans_le hn))
      exact mem_image.mpr ⟨(w i,∑ j ∈ u.erase i, w j),
        mem_product.mpr ⟨mem_insert_of_mem (mem_image_of_mem w (hu hi)),h'⟩,add_sum_erase _ _ hi⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact mem_image.mpr ⟨(0,∑ j ∈ (∅ : Finset ι), w j),
        mem_product.mpr ⟨mem_insert_self _ _,ih ∅ (empty_subset _) (by simp)⟩,zero_add _⟩

def mesh (n : ℕ) (q : ℚ) := q / (6*n)

def grid (h : Finset ℚ) (n : ℕ) : Finset ℚ :=
  (exactSums h 3 ×ˢ (h ×ˢ range (6*n*n+n+1))).image
    (fun z => z.1 + z.2.2 * mesh n z.2.1)

theorem grid_card (h : Finset ℚ) (n : ℕ) :
    (grid h n).card ≤ h.card^3 * (h.card * (6*n*n+n+1)) := by
  unfold grid
  apply card_image_le.trans
  rw [card_product,card_product,card_range]
  exact Nat.mul_le_mul_right _ (exact_card h 3)

theorem round_tail {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) {q t : ℚ} (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hmax : t ≤ n*q) :
    ∃ k ∈ range (6*n*n+n+1),
      t + m*mesh n q ≤ k*mesh n q ∧ k*mesh n q ≤ t + ((m:ℚ)+1)*mesh n q := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hd : 0 < (6:ℚ)*n := by positivity
  rcases hq.eq_or_lt with hh | hh
  · subst q
    simp only [mul_zero] at hmax
    rw [hmax.antisymm ht]
    exact ⟨0,mem_range.mpr (by omega),by simp [mesh]⟩
  have hmesh : 0 < mesh n q := div_pos hh hd
  let k := ⌈t / mesh n q⌉₊
  have hk : k ≤ 6*n*n := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hmesh]
    push_cast
    apply hmax.trans
    change (n:ℚ)*q ≤ (6:ℚ)*n*n*(q/(6*n))
    rw [mul_right_comm _ (n:ℚ) _,mul_div_cancel₀ _ hd.ne',mul_comm]
  have low := (div_le_iff₀ hmesh).mp (Nat.le_ceil (t / mesh n q))
  have high := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht hmesh.le)) hmesh
  rw [add_mul,div_mul_cancel₀ _ hmesh.ne'] at high
  refine ⟨k+m,mem_range.mpr (by omega),?_⟩
  rw [Nat.cast_add]
  unfold k
  constructor <;> linarith only [low,high]

structure Rounded (t : Finset ι) where
  top : Finset ι
  q : ℚ
  value : ℚ
  largest : Largest w t 3 top
  max_nonneg : 0 ≤ q
  max_le : q ≤ ∑ i ∈ t \ top, w i
  max_mem : q = 0 ∨ ∃ i ∈ t \ top, w i = q
  max_dominates : ∀ i ∈ t \ top, w i ≤ q
  listed : value ∈ grid (insert 0 (s.image w)) s.card
  lower : (∑ i ∈ t, w i) + t.card*mesh s.card q ≤ value
  upper : value ≤ (∑ i ∈ t, w i) + ((t.card:ℚ)+1)*mesh s.card q

theorem rounded_exists {t : Finset ι} (ht : t ⊆ s) (hn : 0 < s.card)
    (hw : ∀ i ∈ s, 0 ≤ w i) : Nonempty (Rounded w s t) := by
  obtain ⟨u,hu⟩ := largest_exists w t 3
  have hs : ∀ i ∈ t \ u, 0 ≤ w i := fun i hi => hw i (ht (mem_sdiff.mp hi).1)
  have he : ∃ q, 0 ≤ q ∧ q ≤ (∑ i ∈ t \ u, w i) ∧ (q = 0 ∨ ∃ i ∈ t \ u, w i = q) ∧
      ∀ i ∈ t \ u, w i ≤ q := by
    by_cases h : (t \ u).Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image _ w h
      exact ⟨w i,hs i hi,single_le_sum hs hi,Or.inr ⟨i,hi,rfl⟩,hmax⟩
    · exact ⟨0,le_rfl,sum_nonneg hs,Or.inl rfl,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨q,hq,hq',hmem,hmax⟩ := he
  have hqm : q ∈ insert 0 (s.image w) := by
    rcases hmem with rfl | ⟨i,hi,rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem w (ht (mem_sdiff.mp hi).1))
  have hmax' : (∑ i ∈ t \ u, w i) ≤ s.card*q := by
    have := sum_le_card_nsmul _ _ _ hmax
    rw [nsmul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card ((sdiff_subset : t \ u ⊆ t).trans ht))) hq)
  obtain ⟨k,hk,hlo,hhi⟩ := round_tail hn (card_le_card ht) hq (sum_nonneg hs) hmax'
  have hu' := exact_mem w s u 3 (hu.subset.trans ht) (hu.card.trans_le (min_le_left _ _))
  have hsum : (∑ i ∈ t \ u, w i) + ∑ i ∈ u, w i = ∑ i ∈ t, w i := sum_sdiff hu.subset
  refine ⟨u,q,(∑ i ∈ u, w i) + k*mesh s.card q,hu,hq,hq',hmem,hmax,?_,?_,?_⟩
  · exact mem_image.mpr ⟨((∑ i ∈ u, w i),q,k),
      mem_product.mpr ⟨hu',mem_product.mpr ⟨hqm,hk⟩⟩,rfl⟩
  · linarith only [hsum,hlo]
  · linarith only [hsum,hhi]

namespace Rounded
variable {w s} {t u : Finset ι} (A : Rounded w s t) (B : Rounded w s u)

theorem scale_mono (h : t ⊆ u) : A.q ≤ B.q := by
  rcases A.max_mem with he | ⟨i,hi,he⟩
  · exact he.trans_le B.max_nonneg
  by_contra! hgt
  have hhi := mem_sdiff.mp hi
  have sub : insert i A.top ⊆ B.top := by
    intro j hj
    have hu : j ∈ u ∧ A.q ≤ w j := by
      rcases mem_insert.mp hj with rfl | hj'
      · exact ⟨h hhi.1,he.ge⟩
      · exact ⟨h (A.largest.subset hj'),he.ge.trans (A.largest.order j hj' i hi)⟩
    by_contra hn
    exact hgt.not_ge (hu.2.trans (B.max_dominates j (mem_sdiff.mpr ⟨hu.1,hn⟩)))
  have ht := card_lt_card ((ssubset_iff_of_subset A.largest.subset).mpr ⟨i,hhi⟩)
  have hc := card_le_card sub
  rw [card_insert_of_notMem hhi.2] at hc
  have := A.largest.card
  have := B.largest.card
  omega

theorem lower_sum : (∑ i ∈ t, w i) ≤ A.value := by
  have hq := A.max_nonneg
  exact (le_add_of_nonneg_right (by unfold mesh; positivity)).trans A.lower

theorem extend_le (h : t ⊆ u) {j : ι} (hj : j ∈ u) (hn : j ∉ t)
    (hw : ∀ i ∈ u, 0 ≤ w i) : A.value + w j ≤ B.value := by
  have hsub : insert j t ⊆ u := insert_subset_iff.mpr ⟨hj,h⟩
  have hs := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hw i hi)
  rw [sum_insert hn] at hs
  have hk : (t.card : ℚ) + 1 ≤ u.card := by
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hn] at hcard
    exact_mod_cast hcard
  have hq := A.max_nonneg
  have hg : mesh s.card A.q ≤ mesh s.card B.q :=
    div_le_div_of_nonneg_right (A.scale_mono B h) (by positivity)
  have he := mul_le_mul hk hg (by unfold mesh; positivity) (by positivity)
  linarith only [A.upper, B.lower, hs, he]

theorem upper_remainder (h : t ⊆ s) (hn : 0 < s.card) :
    A.value ≤ (∑ i ∈ t, w i) + (∑ i ∈ t \ A.top, w i)/3 := by
  have hn' : 0 < (s.card : ℚ) := by exact_mod_cast hn
  have hk : (t.card : ℚ)+1 ≤ 2*s.card := by
    have h₁ : (t.card : ℚ) ≤ s.card := Nat.cast_le.mpr (card_le_card h)
    have h₂ : (1:ℚ) ≤ s.card := by exact_mod_cast hn
    linarith
  have hq := A.max_nonneg
  refine A.upper.trans (add_le_add_right ?_ _)
  apply (mul_le_mul_of_nonneg_right hk (show 0 ≤ mesh s.card A.q by unfold mesh; positivity)).trans
  unfold mesh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left A.max_le hn'.le
  linarith only [he]

end Rounded

theorem block_subset (s : Finset ι) (a b : ι) : block s a b ⊆ s := filter_subset _ _

theorem block_mono {s t : Finset ι} (h : t ⊆ s) (a b : ι) : block t a b ⊆ block s a b :=
  filter_subset_filter _ h

theorem block_diff {s t : Finset ι} (a b : ι) :
    block s a b \ block t a b = block (s \ t) a b := by
  ext i
  simp only [block,mem_sdiff,mem_filter]
  tauto

theorem block_bound {all t : Finset ι} (h : s ⊆ all) (ht : t ⊆ s) (hn : 0 < all.card)
    (hs : Slack w s t) (a b : ι) (A : Rounded w all (block t a b)) :
    A.value ≤ ∑ i ∈ block s a b, w i := by
  have he := A.upper_remainder ((block_subset t a b).trans (ht.trans h)) hn
  have hl := hs a b 3 (by decide) A.top A.largest
  have hsum : (∑ i ∈ block s a b \ block t a b, w i) +
      (∑ i ∈ block t a b, w i) = ∑ i ∈ block s a b, w i := sum_sdiff (block_mono ht a b)
  rw [block_diff] at hsum
  linarith only [he,hl,hsum]

end SAP.Quantitative.Thinning
