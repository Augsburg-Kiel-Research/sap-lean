/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerShortPlan

@[expose] public section

/-!
Both types of local reservations fit simultaneously on their respective sides.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}
variable {Z : Rack} {u : Finset ι}

theorem fall_plan (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.localFloor i) :
    E.layout.Can Z u E.claim (Z.budget Q.a (99/100)) := by
  apply local_plan (key := E.target) (d := Q.a) (rate := 795/1000) (cost := 99/100)
    (mult := 25/24) hu (by norm_num) (by norm_num) (Z.budget_nonneg _ (by norm_num))
    (fun p hp => (Z.budget_eq _ _ _ hp).ge) (by norm_num)
    (fun i hi => (hf i hi).1.claim)
    (fun i hi => significant (hf i hi).1.1 (hf i hi).2 ((hf i hi).1.significant (hf i hi).2))
  intro i hi v hv h
  exact floor_competition (hf i hi) v (fun j hj => ⟨hf j (hv hj),h j hj⟩)

theorem rise_plan (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.LocalCeiling i) :
    E.layout.Can Z u E.claim (Z.budget (!Q.a) (787/1000)) := by
  apply local_plan (key := E.priority) (d := !Q.a) (rate := 66/100) (cost := 787/1000)
    (mult := 1) hu (by norm_num) (by norm_num) (Z.budget_nonneg _ (by norm_num))
    (fun p hp => (Z.budget_eq _ _ _ hp).ge) (by norm_num)
    (fun i hi => (hf i hi).rise.claim)
    (fun i hi => significant (hf i hi).rise.1 (hf i hi).large
      ((hf i hi).rise.significant (hf i hi).large))
  intro i hi v hv h
  rw [one_mul]
  exact ceiling_competition (hf i hi) v (fun j hj => ⟨hf j (hv hj),h j hj⟩)

def exactTarget (E : Event Q c) (i : ι) := E.target i = E.w i

theorem rising_plan (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.Rise i ∧ E.Large i) :
    E.layout.Can Z u E.claim (Z.budget (!Q.a) (99/100)) := by
  refine Rack.plan_split E.exactTarget
    (rise_plan (fun _ hi => hu _ (mem_filter.mp hi).1) ?_)
    (under_plan (fun _ hi => hu _ (mem_filter.mp hi).1) ?_) ?_
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact ⟨(hf i hi).1,(hf i hi).2,he⟩
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact ⟨(hf i hi).1,(hf i hi).2,he⟩
  intro p
  unfold Rack.budget
  split <;> norm_num

def Request (E : Event Q c) (i : ι) := E.Fall i ∨ E.Rise i
theorem Request.hard (h : E.Request i) : i ∈ Q.hard c := h.elim And.left And.left

theorem large_plan (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.Request i ∧ E.Large i) :
    E.layout.Can Z u E.claim (fun _ => 99/100) := by
  refine Rack.plan_split E.Fall (fall_plan (fun _ hi => hu _ (mem_filter.mp hi).1) ?_)
    (rising_plan (fun _ hi => hu _ (mem_filter.mp hi).1) ?_) ?_
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact ⟨he,(hf _ hi).2⟩
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact ⟨(hf _ hi).1.resolve_left he,(hf i hi).2⟩
  intro p
  unfold Rack.budget
  cases Q.a <;> cases Z.dir p <;> norm_num

end Event
end
end SAP.Quantitative.Owner
