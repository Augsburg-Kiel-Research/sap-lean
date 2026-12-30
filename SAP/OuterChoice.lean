/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterRecover
public import SAP.CellsPositionTests
public import SAP.SideRecover

@[expose] public section

/-! A witness time that bounds the residual room of every other active
near task. Extra tasks can always use their own start time. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

def watch (P : Classes ι) (i : ι) (t : ℚ) : Prop :=
  (i ∈ P.S → t = P.X.start i) ∧
  (i ∈ P.J → ∀ j ∈ P.near, P.X.Active j t → P.room j ≤ P.room i)

omit [DecidableEq ι] in
theorem not_joint (h : i ∈ P.S) (g : i ∈ P.J) : False :=
  (mem_filter.mp h).2 (mem_filter.mp g).2

omit [DecidableEq ι] in
theorem watching (P : Classes ι) (i : ι) :
    ∃ k, P.X.Active i (P.X.start k) ∧ watch P i (P.X.start k) := by
  by_cases hi : i ∈ P.J
  · obtain ⟨k,hk,hmin⟩ := P.witness (mem_filter.mp hi).1
    obtain ⟨ht,hm⟩ := mem_filter.mp hk
    have common : ∃ l, P.X.Active i (P.X.start l) ∧ P.X.Active k (P.X.start l) := by
      rcases le_total (P.X.start i) (P.X.start k) with h|h
      · exact ⟨k,⟨h,hm.2⟩,le_rfl,P.X.valid k⟩
      · exact ⟨i,⟨le_rfl,P.X.valid i⟩,h,hm.1⟩
    obtain ⟨l,h₁,h₂⟩ := common
    refine ⟨l,h₁,fun h => (not_joint h hi).elim,?_⟩
    intro _ j _ hj
    rw [← hmin]
    exact P.minimum (mem_filter.mpr ⟨ht,P.X.meet_of_active hj h₂⟩)
  exact ⟨i,⟨le_rfl,P.X.valid i⟩,fun _ => rfl,fun h => (hi h).elim⟩

structure Chosen (P : Classes ι) (y : ι → ℝ) (l u : Finset ι) (far col : Bool) : Prop where
  lower : l ⊆ P.J ∪ P.S
  upper : u ⊆ P.J
  long : ∀ i ∈ l ∪ u, i ∈ P.J → shortCutoff * P.room i ≤ P.X.height i
  close : ∀ i ∈ l, i ∈ P.J → y i ≤ (Position.unit 3210:ℝ) * P.X.height i
  bounded : ∀ i ∈ l, i ∈ P.S → y i + P.X.height i ≤ (2:ℝ)^1600 * P.X.height i
  group : ∀ i ∈ l, i ∈ P.S → (far = true ↔ (P.X.height i:ℝ) ≤ y i) ∧ parity (P.X.height i) = col

theorem Chosen.restrict (h : Chosen P y l u far col) {l' u' : Finset ι}
    (hl : l' ⊆ l) (hu : u' ⊆ u) : Chosen P y l' u' far col :=
  ⟨hl.trans h.lower,hu.trans h.upper,fun i hi => h.long i (union_subset_union hl hu hi),
    fun i hi => h.close i (hl hi),fun i hi => h.bounded i (hl hi),fun i hi => h.group i (hl hi)⟩

theorem Chosen.near (h : Chosen P y l u far col) : l ∪ u ⊆ P.near :=
  union_subset (h.lower.trans (union_subset (filter_subset _ _) (filter_subset _ _)))
    (h.upper.trans (filter_subset _ _))

end SAP.Outer
