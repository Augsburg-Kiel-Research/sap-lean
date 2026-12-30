/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerEasyPlan

@[expose] public section

/-!
In either trial, the fractional reservations of ordinary and additional tasks fit together.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}

structure Trial (U : Layout Q c) where
  extra : Finset ι
  credit : ι → ℚ
  charged : extra ⊆ Q.charged c
  bounds : ∀ i ∈ extra, 0 ≤ credit i ∧ credit i ≤ 1
  plan : ∀ (Z : Rack) (u : Finset ι), (∀ i ∈ u, U.Good Z i) →
    (∀ i ∈ u, i ∈ extra) → U.Can Z u credit (fun _ => 999/1000)

def obvious (Q : Data ι) (c : Paint) (L : Line Q.X) : Trial (basic Q c) where
  extra := Q.easy c
  credit _ := ε/7
  charged := filter_subset _ _
  bounds := by intros; norm_num [ε,β]
  plan _ _ := Data.easy_plan L

namespace Event
variable (E : Event Q c)

def down := (Q.hard c).filter E.Fall
def up := (Q.hard c).filter E.Rise
def trial : Trial E.layout where
  extra := E.down ∪ E.up
  credit := E.claim
  charged := by
    intro i hi
    have hh : i ∈ Q.hard c := (mem_union.mp hi).elim
      (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    exact (mem_filter.mp hh).1
  bounds := by
    intro i _
    unfold claim
    split <;> norm_num
  plan _ _ hu hf := Event.plan hu (fun i hi => (mem_union.mp (hf i hi)).imp
    (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2))

end Event

namespace Trial
variable {U : Layout Q c} (T : Trial U)

def tasks := Q.ordinary c ∪ T.extra
def pay (i : ι) := if i ∈ Q.ordinary c then (1:ℚ) else T.credit i
def prize (i : ι) := Q.X.profit i * T.pay i

theorem separate : Disjoint (Q.ordinary c) T.extra := disjoint_left.mpr
  fun _ ho he => (mem_sdiff.mp ho).2 (mem_union_left _ (T.charged he))

theorem small : T.tasks ⊆ Q.S := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact (mem_sdiff.mp h).1
  exact Data.side_in (mem_filter.mp (T.charged h)).1

theorem limits {i : ι} (hi : i ∈ T.tasks) : 0 ≤ T.pay i ∧ T.pay i ≤ 1 := by
  rw [pay]
  split
  · norm_num
  next h => exact T.bounds i ((mem_union.mp hi).resolve_left h)

def normal (Q : Data ι) (c : Paint) (i : ι) := i ∈ Q.ordinary c

theorem reserve {Z : Rack} {u : Finset ι} (hs : u ⊆ T.tasks) (hu : ∀ i ∈ u, U.Good Z i) :
    U.Can Z u T.pay (fun _ => 1) := by
  refine Rack.plan_split (normal Q c)
    (cap₁ := fun _ => 1/1000) (cap₂ := fun _ => 999/1000) ?_ ?_ (fun _ => by norm_num)
  · have hh := Layout.ordinary_plan (Z := Z) (U := U)
      (u := u.filter (normal Q c))
      (fun i hi => hu i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
    exact Rack.Plan.relax hh (fun _ _ => Subset.refl _)
      (fun i hi => (show T.pay i = 1 from ite_eq_left (mem_filter.mp hi).2).symm)
      (fun _ => le_rfl)
  have hh := T.plan Z (u.filter fun i => ¬normal Q c i)
    (fun i hi => hu i (mem_filter.mp hi).1)
    (fun i hi => (mem_union.mp (hs (mem_filter.mp hi).1)).resolve_left (mem_filter.mp hi).2)
  exact Rack.Plan.relax hh (fun _ _ => Subset.refl _)
    (fun i hi => (show T.pay i = T.credit i from ite_eq_right (mem_filter.mp hi).2).symm)
    (fun _ => le_rfl)

end Trial
end
end SAP.Quantitative.Owner
