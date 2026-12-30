/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterPacking
public import SAP.CellsSaturation

@[expose] public section

/-! Only the proof chooses a side and a height parity. Neither choice
enters the list of candidates. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

open Quantitative.Cutoff (shortNames)
open Quantitative.Saturation (prelim)
open Position (Sides extraNames)
open scoped Classical
variable {D : ι → Bool} {a : Bool} {r : Finset ι}

structure Pick (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a far col : Bool)
    (r : Finset ι) : Prop where
  sub : r ⊆ prelim P y D
  side : ∀ i ∈ r, D i = a
  direct : ∀ i ∈ r, far = true ↔ (P.X.height i:ℝ) ≤ Tiny.inward P.X y a i
  color : ∀ i ∈ r, parity (P.X.height i) = col

omit [DecidableEq ι] in
theorem half (X : Instance ι) (r : Finset ι) (f : ι → Bool) :
    ∃ a : Bool, ∃ t ⊆ r, (∀ i ∈ t, f i = a) ∧ X.value r ≤ 2*X.value t := by
  let l := r.filter (fun i => f i = true)
  let u := r.filter (fun i => ¬f i = true)
  have he : X.value l + X.value u = X.value r := sum_filter_add_sum_filter_not _ _ _
  rcases le_total (X.value u) (X.value l) with h|h
  · exact ⟨true,l,filter_subset _ _,fun i hi => (mem_filter.mp hi).2,by linarith⟩
  · exact ⟨false,u,filter_subset _ _,fun i hi => Bool.eq_false_iff.mpr (mem_filter.mp hi).2,
      by linarith⟩

omit [DecidableEq ι] in
theorem choose (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) :
    ∃ a far col r, Pick P y D a far col r ∧ P.X.value (prelim P y D) ≤ 8*P.X.value r := by
  obtain ⟨a,t,ht,at',vt⟩ := half P.X (prelim P y D) D
  obtain ⟨f,u,hu,au,vu⟩ := half P.X t
    (fun i => decide ((P.X.height i:ℝ) ≤ Tiny.inward P.X y a i))
  obtain ⟨c,r,hr,ar,vr⟩ := half P.X u (fun i => parity (P.X.height i))
  refine ⟨a,f,c,r,⟨hr.trans (hu.trans ht),fun i hi => at' i (hu (hr hi)),?_,ar⟩,
    by linarith only [vt,vu,vr]⟩
  intro i hi
  rw [← au i (hr hi),decide_eq_true_iff]

noncomputable def kept (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool) :=
  P.J \ (shortNames P ∪ extraNames P y D a)
noncomputable def lo (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool) :=
  (kept P y D a).filter (fun i => D i = a)
noncomputable def up (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool) :=
  (kept P y D a).filter (fun i => ¬D i = a)

theorem kept_spec (hi : i ∈ kept P y D a) :
    i ∈ P.J ∧ shortCutoff*P.room i ≤ P.X.height i ∧
    (D i = a → Tiny.inward P.X y a i < (Position.unit 3210:ℝ)*P.X.height i) := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
  have ht : shortCutoff*P.room i ≤ P.X.height i :=
    le_of_not_gt fun h => hn (mem_union_left _ (mem_filter.mpr ⟨hj,h⟩))
  exact ⟨hj,ht,fun he => lt_of_not_ge fun h =>
    hn (mem_union_right _ (mem_filter.mpr ⟨hj,ht,he,h⟩))⟩

omit [DecidableEq ι] in
theorem Pick.small (h : Pick P y D a far col r) (hi : i ∈ r) : i ∈ P.S :=
  (mem_filter.mp (h.sub hi)).1

omit [DecidableEq ι] in
theorem Pick.bounded (h : Pick P y D a far col r) (hi : i ∈ r) :
    Tiny.inward P.X y a i + P.X.height i ≤ (2:ℝ)^1600 * P.X.height i := by
  rw [← h.side _ hi]
  exact (mem_filter.mp (h.sub hi)).2

end SAP.Outer
