/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeRebuild

@[expose] public section

/-!
# The gluing invariant of the time graph
-/
namespace SAP.Quantitative.Trim.Time
open Finset Tile Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι}
    {all : Finset ι} {s d : State ι} {es : List (Tile ι)}

theorem assemble (h : (course X).Journey s d es) (hn : es ≠ [])
    (he : ∀ t ∈ es, t ∈ edges X all) : Realized X all s d es := by
  induction h with
  | stay => exact (hn rfl).elim
  | @next t a b xs ht h ih =>
    obtain ⟨hs,hd⟩ := mem_edges (he _ List.mem_cons_self)
    cases xs with
    | nil =>
      cases h
      rw [← ht]
      refine ⟨hs,rfl,rfl,hd,by simp [build,toll],?_⟩
      intro i z hz
      exact free_edge (hz t List.mem_cons_self)
    | cons u us =>
      have hr := ih (List.cons_ne_nil _ _) (fun e he' => he e (List.mem_cons_of_mem _ he'))
      let v := build (u::us)
      have hf : Follows X t v :=
        ⟨(congrArg Prod.fst hr.first).symm,(congrArg Prod.snd hr.first).symm⟩
      have hw : Sound X v := hr.sound
      refine ⟨hf.sound hs hw,?_,?_,disjoint_union_right.mpr ⟨hd,hr.disjoint⟩,?_,?_⟩
      · rw [← ht]; exact Prod.ext (by rfl) (hf.first hs hw)
      · rw [← hr.last]; exact Prod.ext (by rfl) (last hf hs hw)
      · rw [build,hf.pay hs hw,hr.pay]
        simp only [toll,List.map_cons,List.sum_cons]
      · intro i z hz
        exact Free.glue hf hs hw (free_edge (hz _ List.mem_cons_self))
          (hr.free i z fun e he' => hz _ (List.mem_cons_of_mem _ he'))

omit [Fintype ι] in
theorem nonempty (h : (course X).Journey s d es) (hl : s.1 < d.1) : es ≠ [] := by
  rintro rfl
  cases h
  exact lt_irrefl _ hl

theorem start_mem (h : (course X).Journey s d es) (hn : es ≠ [])
    (he : ∀ t ∈ es, t ∈ edges X all) : s ∈ states X all := by
  cases h with
  | stay => exact (hn rfl).elim
  | next ht => exact List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨_,he _ List.mem_cons_self,ht⟩))

theorem end_mem (h : (course X).Journey s d es) (hn : es ≠ [])
    (he : ∀ t ∈ es, t ∈ edges X all) : d ∈ states X all := by
  have hh := h.reverse
  have hm : ∀ t ∈ es.reverse, t ∈ edges X all := fun _ ht => he _ (List.mem_reverse.mp ht)
  have he' : es.reverse ≠ [] := by simpa using hn
  generalize es.reverse = ys at hh hm he'
  cases hh with
  | stay => exact (he' rfl).elim
  | next ht => exact List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨_,hm _ List.mem_cons_self,ht⟩))

end SAP.Quantitative.Trim.Time
