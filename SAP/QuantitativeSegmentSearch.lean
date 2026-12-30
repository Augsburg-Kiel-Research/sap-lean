/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentCompare

@[expose] public section

/-!
# One-sided search with both rows unknown

Take the better of the dissection and the marked-layer solver.
Both operate on the same polynomial menu of addresses and widths.
Only the instance, its schedule and a permission predicate enter
the search. Both comparison placements may vary after the search.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m : ℕ}
    (T : Schedule X m) (ok : ι → Bool) (items : Finset (Item ι)) (levels : Finset ℚ)

def bodies :=
  let D := layers T ok items levels
  (D.solve D.tags).elim Instance.skip output

def weak := X.better (optimize T ok) (bodies T ok (positions X) (widths X))

attribute [local irreducible] Layers.solve search

theorem bodies_valid : X.Valid (bodies T ok items levels) := by
  let D := layers T ok items levels
  change X.Valid ((D.solve D.tags).elim Instance.skip output)
  cases he : D.solve D.tags with
  | none => exact X.skip_valid
  | some x => exact (output_spec ((D.solved (layers_floor _ _ _ _)).1 x he)).1

theorem weak_valid : X.Valid (weak T ok) := by
  unfold weak Instance.better
  split
  · exact bodies_valid _ _ _ _
  · exact optimize_valid _ _

variable {T ok items levels} {a r : Answer ι} {s : Finset ι}

theorem bodies_bound (ha : ExplicitRows T ok items a) (h : Load X r s)
    (ho : Bands.Offered X r a s) (hp : ∀ i ∈ s, ok i)
    (hz : 0 ∈ levels) (hw : ∀ i ∈ s, width X r i ∈ levels)
    (hh : ∀ i ∈ s, 4*X.height i ≤ width X r i)
    {ρ : ℚ} (hr : Layers.Rate X r s ρ) :
    X.value a.tasks + ρ * X.value s ≤ X.value (bodies T ok items levels).tasks := by
  let D := layers T ok items levels
  obtain ⟨x,hx,he⟩ := compare ha h ho hp hz hw hh hr
  have heq : D.solve D.tags = some x := hx
  have hv := (output_spec ((D.solved (layers_floor _ _ _ _)).1 x hx)).2
  change _ ≤ X.value ((D.solve D.tags).elim Instance.skip output).tasks
  rw [heq]
  exact he.trans_eq hv.symm

attribute [local irreducible] bodies

theorem weak_explicit (ha : ExplicitRows T ok (positions X) a)
    (h : Load X r s) (ho : Bands.Offered X r a s) (hp : ∀ i ∈ s, ok i)
    (hw : ∀ i ∈ s, width X r i ∈ widths X) :
    X.value a.tasks + X.value s/4096 ≤ X.value (weak T ok).tasks := by
  let f (i : ι) := width X r i < 4*X.height i
  have hu : s.filter f ⊆ s := filter_subset _ _
  have hv : s.filter (fun i => ¬f i) ⊆ s := filter_subset _ _
  have hc : X.value (s.filter f) + X.value (s.filter (fun i => ¬f i)) = X.value s :=
    sum_filter_add_sum_filter_not _ _ _
  have h₁ : X.value a.tasks + X.value (s.filter f)/23 ≤ X.value (optimize T ok).tasks :=
    profile_bound (levels := widths X) ha (h.restrict hu) (ho.restrict hu) (fun _ hi => hp _ (hu hi))
      (mem_insert_self _ _) (fun _ hi => hw _ (hu hi)) (fun _ hi => (mem_filter.mp hi).2)
  have h₂ := bodies_bound (levels := widths X) ha (h.restrict hv) (ho.restrict hv)
    (fun _ hi => hp _ (hv hi)) (mem_insert_self _ _) (fun _ hi => hw _ (hv hi))
    (fun _ hi => le_of_not_gt (mem_filter.mp hi).2) (ρ := 1/3216) (Or.inl rfl)
  have hs := X.value_nonneg (s.filter f)
  have ht := X.value_nonneg (s.filter (fun i => ¬f i))
  unfold weak Instance.better
  split <;> rename_i hh <;> linarith only [h₁,h₂,hc,hs,ht,hh]

theorem weak_bound (T : Schedule X m) (ok : ι → Bool) (ha : Flush X a) (hr : Flush X r)
    (ht : ∀ i ∈ a.tasks, ok i = false) (hp : ∀ i ∈ s, ok i)
    (h : Load X r s) (ho : Bands.Offered X r (stack X a) s) :
    X.value a.tasks + X.value s/4096 ≤ X.value (weak T ok).tasks :=
  weak_explicit (a := stack X a) (stack_explicit T ok ha ht) h ho hp
    (fun i _ => width_mem (fun _ => hr.two (filter_subset _ _)
      (fun _ hi => (mem_filter.mp hi).2)) i)

end SAP.Quantitative.Path.Sweep
