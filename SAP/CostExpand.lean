/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostArrival
public import SAP.CellsTimeSchedule

@[expose] public section

/-! Place the auxiliary slot labels after all real jobs in the input encoding. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative.Path.Slots
open scoped Low


namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)

def longer (m : ℕ) := D.ids.map orig ++ (List.finRange m).map point

theorem once (m : ℕ) : (D.longer m).Nodup := by
  refine List.nodup_append.mpr ⟨D.nodup.map orig.injective,
    (List.nodup_finRange _).map point.injective,?_⟩
  intro i hi k hk heq
  subst k
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨t,_,e⟩ := List.mem_map.mp hk
  have he : Sum.inr t = (Sum.inl j : D.Label ⊕ Fin m) := congrArg ofLex e
  contradiction

theorem every (i : Quantitative.Path.Slots.Label D.Label m) : i ∈ D.longer m := by
  rcases Quantitative.Path.Slots.cases i with ⟨j,rfl⟩ | ⟨t,rfl⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,D.all _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩)

abbrev expanded : Source :=
  ⟨Quantitative.Path.Slots.Label D.Label m,Quantitative.Path.Slots.data T,
    D.longer m,D.once m,D.every⟩

private theorem index_of_get (i : D.Label) (n : ℕ) (hn : n < D.ids.length)
    (hi : D.ids[n] = i) : D.index i = n := by
  subst i
  exact D.nodup.idxOf_getElem _ hn

theorem real_index (i : D.Label) :
    (D.expanded T).index (orig i) = D.index i := by
  have hi := D.index_lt i
  have hu : D.index i < (D.longer m).length := by simp only [longer,List.length_append,List.length_map]; omega
  have he : (D.longer m)[D.index i] = orig i := by
    simp only [longer]
    rw [List.getElem_append_left (by simpa using hi),List.getElem_map]
    exact congrArg orig (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.all i)))
  exact index_of_get _ _ _ hu he

theorem slot_index (t : Fin m) :
    (D.expanded T).index (point t) = D.ids.length + t.val := by
  have hu : D.ids.length + t.val < (D.longer m).length := by simp [longer]
  have he : (D.longer m)[D.ids.length + t.val] = point t := by
    simp only [longer]
    rw [List.getElem_append_right (by simp)]
    simp
  exact index_of_get _ _ _ hu he

end Source
end SAP.Runtime
