/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointShift

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Color

variable (X : Instance ι) (ids : List ι)
def colors := (List.range 8).flatMap fun r =>
  (family ids.length).map fun f => f ∘ index X ids r

theorem size_colors : (colors X ids).length ≤ 8*(4*(ids.length+1)) := by
  simp only [colors,List.length_flatMap,List.length_map,List.map_const',List.length_range,
    List.sum_replicate_nat]
  exact Nat.mul_le_mul_left _ (family_size _).2

def Good (j : ι → ι) (i : ι) (w : ι → Bool) :=
  w i = true ∧ ∀ k, X.height (j i) ≤ 2*X.height k → X.height k ≤ 2*X.height (j i) → w k = false

theorem choose (all : ∀ i, i ∈ ids) (V : Finset ι) (j : ι → ι)
    (wide : ∀ i ∈ V, 256*X.height i ≤ X.height (j i)) :
    ∃ w ∈ colors X ids, ∃ U ⊆ V, (∀ i ∈ U, Good X j i w) ∧ 3*X.value V ≤ 16*X.value U := by
  obtain ⟨r,hr,hv⟩ := shift X V j
  let W := shifted X V j r
  let b := index X ids r
  have sub : W ⊆ V := filter_subset _ _
  have ne (i) (hi : i ∈ W) : b i ≠ b (j i) := fun h =>
    different r (X.pos i) (X.pos (j i)) (wide i (sub hi)) (unique X ids r all h.symm)
  obtain ⟨f,hf,hu⟩ := select X W b (b ∘ j) ids.length
    (fun i _ => below X ids r all i) (fun i _ => below X ids r all (j i)) ne
  have hm : f ∘ b ∈ colors X ids := List.mem_flatMap.mpr
    ⟨r,List.mem_range.mpr (mem_range.mp hr),List.mem_map.mpr ⟨f,hf,rfl⟩⟩
  refine ⟨_,hm,kept W b (b ∘ j) f,(filter_subset _ _).trans sub,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hi',hj⟩ := Bool.and_eq_true_iff.mp hp
    refine ⟨hi',fun k hl hu => ?_⟩
    have e := aligned (mem_filter.mp hi).2 (X.pos (j i)) (X.pos k) hl hu
    have eb : b k = b (j i) := by unfold b index; rw [e]
    change f (b k) = false
    rw [eb]
    simpa using hj
  · change 3*X.value V ≤ 4*X.value W at hv
    linarith only [hv,hu]

end Color
end SAP.Joint
