/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeCopies

@[expose] public section

/-!
# Choosing the row with the highest overlapping top

The exterior tasks split into two subfamilies. For each, the highest
overlapping top is attained on a specified row. The profile formed by
the zero-profit copies on that row bounds the comparison load and
gives the correct lifetime minima for the entire stack.
-/
namespace SAP.Quantitative.Rows.Copies
open Finset
variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def side (c : Bool) := rows.tasks.filter (fun j => decide (rows.addr j = 0) = c)

def Dominant (c : Bool) (i : ι) :=
  ∀ j ∈ rows.tasks, X.Meet i j → ∃ k ∈ side rows c, X.Meet i k ∧
    ceiling X (stack X rows) j ≤ ceiling X (stack X rows) k

instance (c : Bool) (i : ι) : Decidable (Dominant X rows c i) := by
  unfold Dominant; infer_instance

theorem exists_side (i : ι) : ∃ c : Bool, Dominant X rows c i := by
  let s := rows.tasks.filter (X.Meet i)
  by_cases hn : s.Nonempty
  · obtain ⟨k,hk,hm⟩ := exists_max_image s (ceiling X (stack X rows)) hn
    obtain ⟨hk',ha⟩ := mem_filter.mp hk
    exact ⟨decide (rows.addr k = 0),fun j hj he =>
      ⟨k,mem_filter.mpr ⟨hk',rfl⟩,ha,hm j (mem_filter.mpr ⟨hj,he⟩)⟩⟩
  · exact ⟨true,fun j hj he => False.elim (hn ⟨j,mem_filter.mpr ⟨hj,he⟩⟩)⟩

theorem side_profit (s : Finset ι) :
    X.value s ≤ X.value (s.filter (Dominant X rows true)) +
      X.value (s.filter (Dominant X rows false)) := by
  unfold Instance.value
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨c,hc⟩ := exists_side X rows i
  cases c <;> rw [ite_eq_left hc] <;> split <;> linarith only [X.profit_nonneg i]

def data := extend X (stack X rows)
def profile (c : Bool) := row (side rows c)

variable [LinearOrder ι] {X rows} {s : Finset ι} {y : ι → ℝ} {c : Bool}

theorem load (hr : Flush X rows) (hy : Above X (stack X rows) s y) (c : Bool) :
    Load (data X rows) (profile rows c) (s.map original) := by
  let Y := data X rows
  let a := stack X rows
  let z (x : Label ι) := Sum.elim y (fun _ => 0) (ofLex x)
  apply Rows.Fits.slack_bound (disjoint s (side rows c)).symm
  have above (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ side rows c) (hm : X.Meet i j) :
      z (copy j) + Y.height (copy j) ≤ z (original i) := by
    have hj' : j ∈ a.tasks := (mem_filter.mp hj).1
    change 0 + (ceiling X a j:ℝ) ≤ y i
    rw [zero_add,ceiling_eq hr.stacked hj',Rat.cast_add]
    exact hy.2.2 i hi j hj' hm
  refine ⟨z,?_⟩
  constructor
  · intro j hj
    rcases mem_union.mp hj with h | h
    · obtain ⟨_,_,rfl⟩ := mem_map.mp h
      exact le_rfl
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact hy.1.bottom i hi
  · intro j hj
    rcases mem_union.mp hj with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      have hi' : i ∈ a.tasks := (mem_filter.mp hi).1
      change 0 + (ceiling X a i:ℝ) ≤ X.capacity
      rw [zero_add,ceiling_eq hr.stacked hi',Rat.cast_add]
      exact hr.stacked.top i hi'
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact hy.1.top i hi
  · intro i hi j hj ne hm
    rcases mem_union.mp hi with h₁ | h₁ <;> rcases mem_union.mp hj with h₂ | h₂
    · obtain ⟨r,hr',rfl⟩ := mem_map.mp h₁
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h₂
      obtain ⟨h₁,e₁⟩ := mem_filter.mp hr'
      obtain ⟨h₂,e₂⟩ := mem_filter.mp hq
      have eq := e₁.trans e₂.symm
      rcases hr.distinct h₁ h₂ (fun e => ne (by rw [e])) hm with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
        simp [h,h'] at eq
    · obtain ⟨r,hr',rfl⟩ := mem_map.mp h₁
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h₂
      exact Or.inl (above q hq r hr' (X.meet_symm hm))
    · obtain ⟨r,hr',rfl⟩ := mem_map.mp h₁
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h₂
      exact Or.inr (above r hr' q hq hm)
    · obtain ⟨r,hr',rfl⟩ := mem_map.mp h₁
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h₂
      exact hy.1.sep r hr' q hq (fun e => ne (by rw [e])) hm

omit [LinearOrder ι] in
theorem offered (hr : Flush X rows) (hd : Disjoint rows.tasks s)
    (hc : ∀ i ∈ s, Dominant X rows c i) :
    Bands.Offered (data X rows) (profile rows c) (lift (stack X rows)) (s.map original) := by
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨r,hr',rfl⟩ := mem_map.mp hi
    obtain ⟨q,hq,eq⟩ := mem_map.mp hj
    exact disjoint_left.mp hd hr' (original.injective eq ▸ hq)
  intro i hi j hj hm
  obtain ⟨r,hr',rfl⟩ := mem_map.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hj
  obtain ⟨k,hk,he,hmax⟩ := hc r hr' q hq hm
  have hh := (width_slack (data X rows) (profile rows c) (original r)).height
    (j := copy k) (mem_map.mpr ⟨k,hk,rfl⟩) he
  change _ ≤ X.capacity - ceiling X (stack X rows) k at hh
  rw [ceiling_eq hr.stacked hq] at hmax
  exact hmax.trans (le_sub_comm.mp hh)

end SAP.Quantitative.Rows.Copies
