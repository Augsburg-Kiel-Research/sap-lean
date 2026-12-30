/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointDirections

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Trace
open scoped Classical
variable {R : Trace ι} {V : Finset ι}

theorem merge (X : Instance ι) (V W : Finset ι) :
    X.value (V ∪ W) ≤ X.value V + X.value W := by
  have he : X.value (V ∪ W) + X.value (V ∩ W) = X.value V + X.value W :=
    sum_union_inter
  linarith only [he,X.value_nonneg (V ∩ W)]

theorem Ordered.six (h : R.Ordered V) (X : Instance ι) :
    ∃ d U, U ⊆ V ∧ (∀ i ∈ U, R.clear U d i) ∧ X.value V ≤ 6*X.value U := by
  by_contra! no
  have alone (a : Bool) : 6*X.value (R.alone V a) < X.value V := by
    refine no a _ (filter_subset _ _) ?_
    intro i hi j hj
    exact (mem_filter.mp hi).2 j (mem_filter.mp hj).1
  have pair (a : Bool) : 6*X.value (R.forks V a) < 2*X.value V := by
    have hu := no true (R.top V a) ((filter_subset _ _).trans (R.sub V a))
      (fun i hi j hj => (mem_filter.mp hi).2 j (mem_filter.mp hj).1)
    have hl := no false (R.bot V a) ((filter_subset _ _).trans (R.sub V a))
      (fun _ hi => h.down hi)
    have he : X.value (R.top V a) + X.value (R.bot V a) = X.value (R.forks V a) :=
      sum_filter_add_sum_filter_not _ _ _
    linarith only [hu,hl,he]
  have sub : V ⊆ (R.alone V false ∪ R.alone V true) ∪ (R.forks V false ∪ R.forks V true) := by
    intro i hi
    simp only [mem_union]
    exact or_assoc.mpr (h.cover hi)
  have he := (X.value_mono sub).trans ((merge X _ _).trans
    (add_le_add (merge X _ _) (merge X _ _)))
  linarith only [he,alone true,alone false,pair true,pair false]

end Trace
end SAP.Joint
