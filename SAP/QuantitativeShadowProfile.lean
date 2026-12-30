/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeShadow

@[expose] public section

/-!
# Selecting profile shadows for any stacked comparison

The exterior tasks split into two subfamilies. For each, the highest
overlapping top is attained on a specified row. The profile formed by
the zero-profit copies on that row bounds the comparison load and
gives the correct lifetime minima for the entire stack.
-/
namespace SAP.Quantitative.Rows.Shadow
attribute [local instance] Path.Board.choiceOrder
set_option synthInstance.maxSize 512
open Finset
variable {ι : Type} (X : Instance ι) (rows : Answer ι)


open Copies (side Dominant ceiling ceiling_eq)

theorem supports : ∃ f : ι → Option ι, ∀ i,
    (f i).elim 0 X.height = (stack X rows).addr i := by
  apply Classical.axiomOfChoice (β := fun _ : ι => Option ι)
    (r := fun i j => j.elim 0 X.height = (stack X rows).addr i)
  intro i
  rcases stack_source X rows i with hz | ⟨_,j,_,_,_,he⟩
  · exact ⟨none,hz.symm⟩
  · exact ⟨some j,he.symm⟩

def profile (c : Bool) (f : ι → Option ι) := row (side rows c) f

variable [LinearOrder ι] {X rows} {f : ι → Option ι} {s : Finset ι} {y : ι → ℝ} {c : Bool}

omit [LinearOrder ι] in
theorem support_height (hf : ∀ i, (f i).elim 0 X.height = (stack X rows).addr i)
    (hr : Flush X rows) {i : ι} (hi : i ∈ rows.tasks) :
    (extend X).height (copy f i) = ceiling X (stack X rows) i := by
  change (f i).elim 0 X.height + X.height i = _
  rw [hf,ceiling_eq hr.stacked hi]

theorem load (hf : ∀ i, (f i).elim 0 X.height = (stack X rows).addr i)
    (hr : Flush X rows) (hy : Above X (stack X rows) s y) (c : Bool) :
    Load (extend X) (profile rows c f) (s.map original) := by
  let Y := extend X
  let a := stack X rows
  let z (x : Label ι) := Sum.elim y (fun _ => 0) (ofLex x)
  apply Rows.Fits.slack_bound (disjoint s (side rows c) f).symm
  have above (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ side rows c) (hm : X.Meet i j) :
      z (copy f j) + Y.height (copy f j) ≤ z (original i) := by
    have hj' : j ∈ a.tasks := (mem_filter.mp hj).1
    rw [support_height hf hr hj']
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
      change 0 + ((extend X).height (copy f i):ℝ) ≤ X.capacity
      rw [support_height hf hr hi']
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
theorem offered (hf : ∀ i, (f i).elim 0 X.height = (stack X rows).addr i)
    (hr : Flush X rows) (hd : Disjoint rows.tasks s)
    (hc : ∀ i ∈ s, Dominant X rows c i) :
    Bands.Offered (extend X) (profile rows c f) (lift (stack X rows)) (s.map original) := by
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
  have hh := (width_slack (extend X) (profile rows c f) (original r)).height
    (j := copy f k) (mem_map.mpr ⟨k,hk,rfl⟩) he
  rw [support_height hf hr (mem_filter.mp hk).1] at hh
  rw [ceiling_eq hr.stacked hq] at hmax
  exact hmax.trans (le_sub_comm.mp hh)

end SAP.Quantitative.Rows.Shadow
