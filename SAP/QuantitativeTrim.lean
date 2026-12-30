/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeUnknownMenu

@[expose] public section

/-!
# Minimum profit loss to obtain the local load bound

The minimization is used only on the comparison side. No enumeration
of subfamilies is part of the algorithm. The loss is subadditive
across a time cut where the two families are disjoint.
-/
noncomputable section
namespace SAP.Quantitative.Trim
open Finset Rows
variable {ι : Type} (X : Instance ι) (a : Answer ι) (s : Finset ι)

def counts (t z : ℚ) (i : ι) := X.Active i t ∧ width X a i ≤ z

instance (t z : ℚ) (i : ι) : Decidable (counts X a t z i) := by unfold counts; infer_instance

structure Thin : Prop where
  tiny : ∀ i ∈ s, X.height i ≤ width X a i / 2^300
  load : ∀ t z, 0 < z → ∑ i ∈ s.filter (counts X a t z), X.height i ≤ z/464

theorem thin_empty : Thin X a ∅ := by
  refine ⟨by simp,?_⟩
  intro t z hz
  simp
  positivity

def pool : Finset (Finset ι) := by
  classical
  exact s.powerset.filter (Thin X a)

theorem mem_pool (v : Finset ι) : v ∈ pool X a s ↔ v ⊆ s ∧ Thin X a v := by
  classical
  simp [pool]

theorem exists_best : ∃ v ⊆ s, Thin X a v ∧ ∀ u ⊆ s, Thin X a u → X.value u ≤ X.value v := by
  obtain ⟨v,hv,he⟩ := exists_max_image (pool X a s) X.value
    ⟨∅,(mem_pool _ _ _ _).mpr ⟨empty_subset _,thin_empty _ _⟩⟩
  obtain ⟨hs,ht⟩ := (mem_pool _ _ _ _).mp hv
  exact ⟨v,hs,ht,fun u hu hh => he _ ((mem_pool _ _ _ _).mpr ⟨hu,hh⟩)⟩

def best := Classical.choose (exists_best X a s)

theorem best_spec : best X a s ⊆ s ∧ Thin X a (best X a s) ∧
    ∀ u ⊆ s, Thin X a u → X.value u ≤ X.value (best X a s) :=
  Classical.choose_spec (exists_best X a s)

def cost := X.value s - X.value (best X a s)

theorem cost_nonneg : 0 ≤ cost X a s :=
  sub_nonneg.mpr (X.value_mono (best_spec X a s).1)

variable {X a s} {v u : Finset ι} [DecidableEq ι]

theorem join (hs : Thin X a s) (hv : Thin X a v)
    (hd : ∀ i ∈ s, ∀ j ∈ v, ¬X.Meet i j) : Thin X a (s ∪ v) := by
  constructor
  · intro i hi
    exact (mem_union.mp hi).elim (hs.tiny i) (hv.tiny i)
  intro t z hz
  rw [filter_union]
  by_cases hn : (s.filter (counts X a t z)).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hi,ha,_⟩ := mem_filter.mp hi
    have he : v.filter (counts X a t z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj,hb,_⟩ := mem_filter.mp hj
      exact hd _ hi _ hj (X.meet_of_active ha hb)
    rw [he,union_empty]
    exact hs.load t z hz
  · rw [not_nonempty_iff_eq_empty.mp hn,empty_union]
    exact hv.load t z hz

theorem subadditive (he : u = s ∪ v) (hd : ∀ i ∈ s, ∀ j ∈ v, ¬ X.Meet i j) :
    cost X a u ≤ cost X a s + cost X a v := by
  have hh : Disjoint s v := disjoint_left.mpr fun i hi hj =>
    hd i hi i hj (X.meet_of_active (X.active_start _) (X.active_start _))
  obtain ⟨hs,ht,_⟩ := best_spec X a s
  obtain ⟨hv,hw,_⟩ := best_spec X a v
  have hu := join ht hw (fun i hi j hj => hd i (hs hi) j (hv hj))
  subst u
  have hb := (best_spec X a (s ∪ v)).2.2 _ (union_subset_union hs hv) hu
  have h₁ : X.value (s ∪ v) = X.value s + X.value v := sum_union hh
  have h₂ : X.value (best X a s ∪ best X a v) =
      X.value (best X a s) + X.value (best X a v) := sum_union (hh.mono hs hv)
  unfold cost
  linarith only [h₁,h₂,hb]

end SAP.Quantitative.Trim
