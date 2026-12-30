/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Lower

@[expose] public section

/-!
# Reading a family of blocked intervals

A cell label is an occurrence, not a point. The batch of an occurrence is
the pair (point, copy). Its rank is the pair (test, copy). Both may be
represented by arbitrary labels. The order of ranks plays no role here.
-/

namespace SAP.Lower
open Finset

variable {ι β τ : Type} [DecidableEq ι] [DecidableEq β] [DecidableEq τ] [Fintype τ]

def Consecutive (batch : ι → β) (pos : ι → ℕ) : Prop :=
  ∀ x y z, pos x ≤ pos y → pos y ≤ pos z → batch x = batch z → batch x = batch y

/-- Batches having occurrences strictly below a cut and at or above it. -/
def crossing (cells : Finset ι) (batch : ι → β) (pos : ι → ℕ) (c : ℕ) : Finset β :=
  ((cells.filter (fun i => pos i < c)).image batch) ∩
    ((cells.filter (fun i => c ≤ pos i)).image batch)

omit [DecidableEq ι] in
theorem mem_crossing {cells : Finset ι} {batch : ι → β} {pos : ι → ℕ} {c : ℕ} {w : β} :
    w ∈ crossing cells batch pos c ↔
      (∃ i ∈ cells, pos i < c ∧ batch i = w) ∧ (∃ j ∈ cells, c ≤ pos j ∧ batch j = w) := by
  simp [crossing, and_assoc]

omit [DecidableEq ι] in
theorem crossing_card {cells : Finset ι} {batch : ι → β} {pos : ι → ℕ}
    (hc : Consecutive batch pos) (c : ℕ) : (crossing cells batch pos c).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨⟨i, _, hi, hia⟩, ⟨j, _, hj, hja⟩⟩ := mem_crossing.mp ha
  obtain ⟨⟨k, _, hk, hkb⟩, ⟨l, _, hl, hlb⟩⟩ := mem_crossing.mp hb
  rcases le_total (pos i) (pos k) with h | h
  · have he := hc i k j h (hk.le.trans hj) (hia.trans hja.symm)
    exact hia.symm.trans (he.trans hkb)
  · have he := hc k i l h (hi.le.trans hl) (hkb.trans hlb.symm)
    exact hia.symm.trans (he.symm.trans hkb)

def blocked (cells : Finset ι) (pos : ι → ℕ) (intervals : Finset (ℕ × ℕ)) : Finset ι :=
  intervals.biUnion fun r => cells.filter fun i => r.1 ≤ pos i ∧ pos i < r.2

theorem mem_blocked {cells : Finset ι} {pos : ι → ℕ} {intervals : Finset (ℕ × ℕ)} {i : ι} :
    i ∈ blocked cells pos intervals ↔
      ∃ r ∈ intervals, i ∈ cells ∧ r.1 ≤ pos i ∧ pos i < r.2 := by
  simp [blocked]

theorem blocked_subset (cells : Finset ι) (pos : ι → ℕ) (intervals : Finset (ℕ × ℕ)) :
    blocked cells pos intervals ⊆ cells := by
  intro i hi
  obtain ⟨_, _, hi', _⟩ := mem_blocked.mp hi
  exact hi'

def expand (cells : Finset ι) (batch : ι → β) (s : Finset ι) : Finset ι :=
  cells.filter fun i => batch i ∈ s.image batch

omit [DecidableEq ι] in
theorem expand_subset {cells s : Finset ι} (h : s ⊆ cells) (batch : ι → β) :
    s ⊆ expand cells batch s := fun _ hi => mem_filter.mpr ⟨h hi, mem_image_of_mem batch hi⟩

/-- Opening a batch if any of its occurrences is open costs at most two
batch sizes per interval. Intervals need not be disjoint or nonempty. -/
theorem expand_card {cells : Finset ι} {pos : ι → ℕ} {batch : ι → β}
    (hc : Consecutive batch pos) {n₀ : ℕ}
    (hm : ∀ w, (cells.filter (fun i => batch i = w)).card ≤ n₀)
    (intervals : Finset (ℕ × ℕ)) :
    let s := cells \ blocked cells pos intervals
    (expand cells batch s).card ≤ s.card + intervals.card*2*n₀ := by
  intro s
  let cuts (r : ℕ × ℕ) := crossing cells batch pos r.1 ∪ crossing cells batch pos r.2
  let bad := intervals.biUnion cuts
  have hc' (r : ℕ × ℕ) : (cuts r).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (crossing_card hc _) (crossing_card hc _))
  have hb : bad.card ≤ intervals.card*2 := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul intervals (fun r => (cuts r).card) 2 (fun r _ => hc' r)
  let fiber w := cells.filter fun i => batch i = w
  have hsub : expand cells batch s ⊆ s ∪ bad.biUnion fiber := by
    intro i hi
    obtain ⟨hic, him⟩ := mem_filter.mp hi
    obtain ⟨j, hj, hji⟩ := mem_image.mp him
    obtain ⟨hjc,hju⟩ := mem_sdiff.mp hj
    by_cases h : i ∈ blocked cells pos intervals
    · obtain ⟨r, hr, _, hil, hir⟩ := mem_blocked.mp h
      have hbad : batch i ∈ cuts r := by
        by_cases hjl : r.1 ≤ pos j
        · have hjr : r.2 ≤ pos j := le_of_not_gt fun h' =>
            hju (mem_blocked.mpr ⟨r, hr, hjc, hjl, h'⟩)
          exact mem_union_right _ (mem_crossing.mpr
            ⟨⟨i,hic,hir,rfl⟩,⟨j,hjc,hjr,hji⟩⟩)
        · exact mem_union_left _ (mem_crossing.mpr
            ⟨⟨j,hjc,lt_of_not_ge hjl,hji⟩,⟨i,hic,hil,rfl⟩⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨batch i, mem_biUnion.mpr ⟨r,hr,hbad⟩, mem_filter.mpr ⟨hic,rfl⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hic,h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right n₀ hb))
  simpa using sum_le_card_nsmul bad (fun w => (fiber w).card) n₀ (fun w _ => hm w)

/-- Three unit rewards are offered for each test. -/
def reward (rank : ι → τ) (s : Finset ι) : ℕ :=
  ∑ r, min 3 (s.filter fun i => rank i = r).card

omit [DecidableEq ι] in
theorem reward_mono (rank : ι → τ) {s s' : Finset ι} (h : s ⊆ s') :
    reward rank s ≤ reward rank s' :=
  sum_le_sum fun _ _ => min_le_min_left _ (card_le_card (filter_subset_filter _ h))

omit [DecidableEq ι] in
/-- The selected cells are images of distinct designated rewards. -/
theorem designated_le_reward (rank : ι → τ) {s z : Finset ι} (hz : z ⊆ s)
    (hm : ∀ r, (z.filter fun i => rank i = r).card ≤ 3) :
    z.card ≤ reward rank s := by
  refine le_trans ?_ (reward_mono rank hz)
  have he := card_eq_sum_card_fiberwise
    (show Set.MapsTo rank (↑z : Set ι) (↑(univ : Finset τ) : Set τ) from fun i _ => mem_univ _)
  rw [he]
  exact sum_le_sum fun r _ => le_min (hm r) le_rfl

/-- The scaled No promise for a uniform copy. Batch labels include the copy.
Only sets that give one answer per batch are tested. -/
def NoPromise (cells : Finset ι) (batch : ι → β) (rank : ι → τ) (ξ : ℚ) : Prop :=
  ∀ a : Finset β, let s := cells.filter fun i => batch i ∈ a
    (reward rank s : ℚ) ≤ cells.card*f +
      slope*max ((s.card : ℚ)-t*cells.card) 0 + cells.card*ξ

theorem read_no {cells : Finset ι} {pos : ι → ℕ} {batch : ι → β} {rank : ι → τ}
    {ξ y : ℚ} {n₀ P : ℕ} {intervals : Finset (ℕ × ℕ)}
    (hc : Consecutive batch pos) (hm : ∀ w, (cells.filter (fun i => batch i = w)).card ≤ n₀)
    (hno : NoPromise cells batch rank ξ) (hI : intervals.card ≤ 2*P)
    (hy : y ≤ (blocked cells pos intervals).card) (hy' : y ≤ p*cells.card) :
    (reward rank (cells \ blocked cells pos intervals) : ℚ) ≤
      cells.card*f+slope*(p*cells.card-y)+cells.card*ξ+4*P*n₀ := by
  let s := cells \ blocked cells pos intervals
  have hw : (reward rank s : ℚ) ≤ reward rank (expand cells batch s) :=
    Nat.cast_le.mpr (reward_mono rank (expand_subset sdiff_subset batch))
  have hsize : (expand cells batch s).card ≤ s.card + 4*P*n₀ := by
    refine (expand_card hc hm intervals).trans (Nat.add_le_add_left ?_ _)
    exact Nat.mul_le_mul_right _ (by omega)
  have hsize' : ((expand cells batch s).card : ℚ) ≤ s.card + 4*P*n₀ := by exact_mod_cast hsize
  have hsum : (s.card : ℚ) + (blocked cells pos intervals).card = cells.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (blocked_subset cells pos intervals)
  have hpos : (0 : ℚ) ≤ 4*P*n₀ := by positivity
  have hμ : max (((expand cells batch s).card : ℚ)-t*cells.card) 0 ≤
      p*cells.card-y+4*P*n₀ := by
    apply max_le
    · unfold p
      linarith
    · linarith
  have hsl : 0 ≤ slope := by norm_num [slope]
  have hsl' : slope ≤ 1 := by norm_num [slope]
  have he := mul_le_mul_of_nonneg_left hμ hsl
  have he' := mul_le_mul_of_nonneg_right hsl' hpos
  have ha : (reward rank (expand cells batch s) : ℚ) ≤ cells.card*f +
      slope*max (((expand cells batch s).card : ℚ)-t*cells.card) 0 + cells.card*ξ :=
    hno (s.image batch)
  exact hw.trans (ha.trans (by linarith))

end SAP.Lower
