/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeStack

@[expose] public section

/-!
# Reflection after deletions and the two leaf comparisons

Reflect any union of connected components after deleting row tasks.
The slack guarantee always refers to the original rows. In particular,
retaining one whole row together with every leaf leaves the original
minimum slack available on the ceiling, in either orientation.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def orient (keep : Finset ι) (side : ι → Bool) : Answer ι :=
  ⟨keep,fun i => if decide (rows.addr i = 0) = side i then 0 else X.capacity - X.height i⟩

variable {X rows} {keep : Finset ι} {side : ι → Bool} {i j : ι} {b : ℚ}

theorem Flush.orient (hr : Flush X rows) (hs : keep ⊆ rows.tasks)
    (agree : ∀ i ∈ keep, ∀ j ∈ keep, X.Meet i j → side i = side j) :
    Flush X (Rows.orient X rows keep side) := by
  let a := Rows.orient X rows keep side
  have limits' (i : ι) (hi : i ∈ keep) :
      0 ≤ a.addr i ∧ a.addr i + X.height i ≤ X.capacity := by
    have hh := hr.valid.height i (hs hi)
    simp only [a,Rows.orient]
    split <;> constructor <;> linarith
  refine ⟨⟨fun i hi => Rat.cast_nonneg.mpr (limits' i hi).1,?_,?_⟩,?_⟩
  · intro i hi
    rw [← Rat.cast_add]
    exact Rat.cast_le.mpr (limits' i hi).2
  · intro i hi j hj ne hm
    have hp := hr.valid.pair (hs hi) (hs hj) ne hm
    have hij := agree i hi j hj hm
    simp only [Rows.orient,hij,← Rat.cast_add,Rat.cast_le]
    rcases hr.distinct (hs hi) (hs hj) ne hm with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
      cases side j <;> simp [h,h'] <;> first | left; linarith | right; linarith
  · intro i _
    simp only [Rows.orient]
    split
    · exact Or.inl rfl
    · exact Or.inr (sub_add_cancel _ _)


theorem HasSlack.restrict (h : HasSlack X rows i b) {a : Answer ι}
    (hs : a.tasks ⊆ rows.tasks) : HasSlack X a i b := by
  intro t ha
  have hl : live X a t ⊆ live X rows t :=
    filter_subset_filter _ hs
  exact (h t ha).trans (sub_le_sub_left
    (sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => (X.pos j).le)) _)

theorem Dangerous.original {a : Answer ι} (hd : Dangerous X a i j b)
    (hs : a.tasks ⊆ rows.tasks) : Dangerous X rows i j b := by
  obtain ⟨hj,hm,t,ha,hl⟩ := hd
  have he : live X a t ⊆ live X rows t :=
    filter_subset_filter _ hs
  exact ⟨hs hj,hm,t,ha,lt_of_le_of_lt (sub_le_sub_left
    (sum_le_sum_of_subset_of_nonneg he (fun j _ _ => (X.pos j).le)) _) hl⟩

variable [LinearOrder ι]

/-- All dangerous neighbors that survive the cut must be on the floor. -/
theorem Flush.offers (hr : Flush X rows) (hs : keep ⊆ rows.tasks)
    (agree : ∀ i ∈ keep, ∀ j ∈ keep, X.Meet i j → side i = side j)
    (h : HasSlack X rows i b)
    (good : ∀ j ∈ keep, Dangerous X rows i j b → decide (rows.addr j = 0) = side j)
    (hj : j ∈ keep) (hm : X.Meet i j) :
    (stack X (Rows.orient X rows keep side)).addr j + X.height j ≤ X.capacity - b := by
  have hh : (Rows.orient X rows keep side).tasks ⊆ rows.tasks := hs
  apply (hr.orient hs agree).ceiling_free (h.restrict hh) _ hj hm
  intro k hk
  exact ite_eq_left (good k hk.1 (hk.original hh))

variable (X rows)

def retain (c : Bool) :=
  rows.tasks.filter (fun j => decide (rows.addr j = 0) = c ∨ j ∈ leaves X rows)

def withLeaves (c : Bool) :=
  stack X (Rows.orient X rows (retain X rows c) (fun _ => c))

theorem retain_sub (c : Bool) : retain X rows c ⊆ rows.tasks := filter_subset _ _

variable {X rows}

theorem Flush.withLeaves_valid (hr : Flush X rows) (c : Bool) : X.Valid (withLeaves X rows c) :=
  (hr.orient (retain_sub X rows c) (side := fun _ => c) (by intros; rfl)).stacked

theorem Flush.withLeaves_clear (hr : Flush X rows) (c : Bool) (h : HasSlack X rows i b)
    (hj : j ∈ (withLeaves X rows c).tasks) (hm : X.Meet i j) :
    (withLeaves X rows c).addr j + X.height j ≤ X.capacity - b := by
  apply hr.offers (retain_sub X rows c) (side := fun _ => c) (by intros; rfl) h _ hj hm
  intro k hk hd
  exact (mem_filter.mp hk).2.resolve_right fun hl =>
    (mem_sdiff.mp hl).2 (hd.spine_mem hr h)

theorem withLeaves_sum (X : Instance ι) (rows : Answer ι) :
    X.value (withLeaves X rows true).tasks + X.value (withLeaves X rows false).tasks =
      X.value rows.tasks + X.value (leaves X rows) := by
  have he : leaves X rows = rows.tasks.filter (fun j => j ∈ leaves X rows) := by
    ext j
    rw [mem_filter]
    exact ⟨fun h => ⟨(mem_sdiff.mp h).1,h⟩,And.right⟩
  change X.value (retain X rows true) + X.value (retain X rows false) = _
  conv => rhs; rhs; rw [he]
  unfold Instance.value retain
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ leaves X rows <;> by_cases hz : rows.addr j = 0 <;> simp [hj,hz]

/-- At least one choice of side retains half the full profit and half
the leaf profit in addition, with full ceiling clearance for every task. -/
theorem Flush.leaf_comparison (hr : Flush X rows) :
    ∃ c : Bool, X.Valid (withLeaves X rows c) ∧
      X.value rows.tasks + X.value (leaves X rows) ≤ 2*X.value (withLeaves X rows c).tasks ∧
      ∀ i b, HasSlack X rows i b → ∀ j ∈ (withLeaves X rows c).tasks, X.Meet i j →
        (withLeaves X rows c).addr j + X.height j ≤ X.capacity - b := by
  have he := withLeaves_sum X rows
  rcases le_total (X.value (withLeaves X rows true).tasks)
      (X.value (withLeaves X rows false).tasks) with h | h
  · exact ⟨false,hr.withLeaves_valid false,by linarith only [he,h],
      fun _ _ h _ hj => hr.withLeaves_clear false h hj⟩
  · exact ⟨true,hr.withLeaves_valid true,by linarith only [he,h],
      fun _ _ h _ hj => hr.withLeaves_clear true h hj⟩

end SAP.Quantitative.Rows
