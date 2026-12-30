/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerCapped

@[expose] public section

/-!
Requests set aside below the cap have a small pre-deletion minimum. They use a separate uniform assignment.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}
variable {Z : Rack} {u : Finset ι}

theorem shallow (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.Request i ∧ ¬E.Above i ∧ ¬E.Large i)
    {r : ℚ} (hr : 0 ≤ r) (hr' : r ≤ 1) (he : ∀ i ∈ u, E.claim i = r) :
    E.layout.Can Z u E.claim (fun _ => 1/2000) := by
  have hh := Data.by_size E.L (u := u) (fun _ hi => (hu _ hi).1) (Q.sub c)
    (s := E.w) (K := 1/(24*2^20)) (by norm_num)
    (fun _ hi => Data.M_pos (hu _ hi).1 E.floor) (by
      intro i hi
      obtain ⟨_,ha,hl⟩ := hf i hi
      have ht : E.target i < E.w i/2^20 :=
        lt_of_not_ge (fun h => hl ⟨lt_of_not_ge ha,h⟩)
      have hw : 0 < E.w i := Data.M_pos (hu _ hi).1 E.floor
      unfold target at ht
      rcases min_lt_iff.mp ht with h|h <;> linarith only [h,hw])
  refine Layout.uniform (l := 2/100) (r := 8/100) (n := 140) (q := 59/1000) (rate := r)
    hu hh (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hr he ?_ (fun _ => by linarith only [hr'])
  intro i hi
  obtain ⟨hf,ha,_⟩ := hf i hi
  rcases hf with h|h
  · exact ⟨_,small_band (hu _ hi) h.free⟩
  exact ⟨_,small_band (hu _ hi) (h.free (le_of_not_ge ha))⟩

theorem small_plan (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.Request i ∧ ¬E.Large i) :
    E.layout.Can Z u E.claim (fun _ => 9/1000) := by
  refine Rack.plan_split E.Above (cap₁ := fun _ => 8/1000) (cap₂ := fun _ => 1/1000)
    ?_ ?_ (fun _ => by norm_num)
  · refine Rack.plan_split E.Fall
      (above_floor (fun _ hi => hu _ (mem_filter.mp (mem_filter.mp hi).1).1) ?_)
      (above_ceiling (fun _ hi => hu _ (mem_filter.mp (mem_filter.mp hi).1).1) ?_)
      (fun _ => by norm_num)
    · intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact ⟨h,(mem_filter.mp hi).2⟩
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    exact ⟨(hf i hi).1.resolve_left h,ha⟩
  have ht (i : ι) (hi : i ∈ u.filter fun j => ¬E.Above j) :
      E.layout.Good Z i ∧ E.Request i ∧ ¬E.Above i ∧ ¬E.Large i := by
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    exact ⟨hu _ hi,(hf i hi).1,ha,(hf i hi).2⟩
  refine Rack.plan_split E.Fall
    (shallow (fun _ hi => (ht _ (mem_filter.mp hi).1).1)
      (fun _ hi => (ht _ (mem_filter.mp hi).1).2) (r := 795/1000) (by norm_num) (by norm_num) ?_)
    (shallow (fun _ hi => (ht _ (mem_filter.mp hi).1).1)
      (fun _ hi => (ht _ (mem_filter.mp hi).1).2) (r := 66/100) (by norm_num) (by norm_num) ?_)
    (fun _ => by norm_num)
  · exact fun _ hi => Fall.claim (mem_filter.mp hi).2
  exact fun _ hi => Rise.claim ((ht _ (mem_filter.mp hi).1).2.1.resolve_left (mem_filter.mp hi).2)

theorem plan (hu : ∀ i ∈ u, E.layout.Good Z i) (hf : ∀ i ∈ u, E.Request i) :
    E.layout.Can Z u E.claim (fun _ => 999/1000) := by
  refine Rack.plan_split E.Large
    (large_plan (fun _ hi => hu _ (mem_filter.mp hi).1)
      (fun _ hi => ⟨hf _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩))
    (small_plan (fun _ hi => hu _ (mem_filter.mp hi).1)
      (fun _ hi => ⟨hf _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩))
    (fun _ => by norm_num)

end Event
end
end SAP.Quantitative.Owner
