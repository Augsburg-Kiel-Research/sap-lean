/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Regions

@[expose] public section

/-! Move the endpoints of real cuts back to rational coordinates. All
tests against a fixed finite set are preserved, in both directions. -/
namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section
open scoped Classical

structure Axis where
  map : ℚ → ℝ
  strict : StrictMono map

namespace Axis
variable (f : Axis) (E : Finset ℚ)

def Same (x : ℝ) (z : ℚ) : Prop :=
  ∀ a ∈ E, (a ≤ z ↔ f.map a ≤ x) ∧ (z ≤ a ↔ x ≤ f.map a)

theorem between (x : ℝ) : ∃ z, f.Same E x z := by
  by_cases h : ∃ a ∈ E, f.map a = x
  · obtain ⟨a,ha,rfl⟩ := h
    exact ⟨a,fun b _ => ⟨f.strict.le_iff_le.symm,f.strict.le_iff_le.symm⟩⟩
  let L := E.filter fun a => f.map a < x
  let R := E.filter fun a => x < f.map a
  have pair (a) (ha : a ∈ L) (b) (hb : b ∈ R) : a < b :=
    f.strict.lt_iff_lt.mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2)
  have ex : ∃ z, (∀ a ∈ L, a < z) ∧ ∀ b ∈ R, z < b := by
    by_cases hl : L.Nonempty
    · by_cases hr : R.Nonempty
      · obtain ⟨z,hz,hz'⟩ := exists_between (pair _ (max'_mem L hl) _ (min'_mem R hr))
        exact ⟨z,fun a ha => (le_max' _ _ ha).trans_lt hz,
          fun b hb => hz'.trans_le (min'_le _ _ hb)⟩
      · exact ⟨L.max' hl + 1,fun a ha =>
          (le_max' _ _ ha).trans_lt (lt_add_one _),fun b hb => (hr ⟨b,hb⟩).elim⟩
    · by_cases hr : R.Nonempty
      · exact ⟨R.min' hr - 1,fun a ha => (hl ⟨a,ha⟩).elim,fun b hb =>
          (sub_lt_self _ zero_lt_one).trans_le (min'_le _ _ hb)⟩
      · exact ⟨0,fun a ha => (hl ⟨a,ha⟩).elim,fun b hb => (hr ⟨b,hb⟩).elim⟩
  obtain ⟨z,left,right⟩ := ex
  refine ⟨z,fun a ha => ?_⟩
  rcases lt_or_gt_of_ne (show f.map a ≠ x from fun e => h ⟨a,ha,e⟩) with lt|gt
  · have l := left a (mem_filter.mpr ⟨ha,lt⟩)
    exact ⟨iff_of_true l.le lt.le,iff_of_false l.not_ge lt.not_ge⟩
  · have r := right a (mem_filter.mpr ⟨ha,gt⟩)
    exact ⟨iff_of_false r.not_ge gt.not_ge,iff_of_true r.le gt.le⟩

def snap (x : ℝ) : ℚ := (f.between E x).choose

theorem same (x : ℝ) : f.Same E x (f.snap E x) := (f.between E x).choose_spec

def span (l h : ℝ) : Span :=
  ⟨f.snap E l, max (f.snap E l) (f.snap E h),le_max_left _ _⟩

theorem span_hit {l h : ℝ} (lh : l ≤ h) {v : Span} (hl : v.lo ∈ E) (hh : v.hi ∈ E) :
    (∃ x, (f.span E l h).Has x ∧ v.Has x) ↔
      ∃ x ∈ Set.Icc l h, x ∈ Set.Icc (f.map v.lo) (f.map v.hi) := by
  rw [span_test,neg_le_neg_iff]
  simp only [span,le_max_iff,(f.same E l _ hl).1,(f.same E h _ hl).1,(f.same E l _ hh).2]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨max l (f.map v.lo),⟨le_max_left _ _,max_le lh (ha.elim (·.trans lh) id)⟩,
      le_max_right _ _,max_le hb (f.strict.monotone v.valid)⟩
  · rintro ⟨x,⟨a,b⟩,c,d⟩
    exact ⟨Or.inr (c.trans b),a.trans d⟩

theorem span_single (l : ℝ) : f.span E l l = singletonSpan (f.snap E l) := by
  simp [span,singletonSpan]

end Axis
end
end SAP.Contact.Drawing
