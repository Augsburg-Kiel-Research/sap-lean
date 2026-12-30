/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabChain

@[expose] public section

/-!
# Alternating address scales

The sorted lists contain only exponents of possible window
limits. Their size is independent of the bit length of the input.
-/
namespace SAP.Quantitative.Trim
open Finset Tiny Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι)

def possible (p q : ℚ) (d : Zone) := insert (Zone.extent X p q d)
  ((insert 0 (univ.image X.height)).image (fun t =>
    if d.forward then X.capacity - t - d.origin p q else d.origin p q - t))

variable {X} {a : Answer ι} {p q : ℚ} {d : Zone} {i : ι}

omit [LinearOrder ι] in
theorem upper_mem (ha : Flush X a) (i : ι) :
    ∃ t ∈ insert 0 (univ.image X.height), upper X a i = X.capacity - t := by
  have hh : upper X a i ∈ insert X.capacity
      ((a.tasks.filter (fun j => X.Meet i j ∧ a.addr j ≠ 0)).image a.addr) := min'_mem _ _
  rcases mem_insert.mp hh with he|he
  · exact ⟨0,mem_insert_self _ _,by rw [he,sub_zero]⟩
  obtain ⟨j,hj,hj'⟩ := mem_image.mp he
  obtain ⟨hj,_,he⟩ := mem_filter.mp hj
  exact ⟨X.height j,mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),
    hj'.symm.trans (eq_sub_of_add_eq ((ha.edges j hj).resolve_left he))⟩

omit [LinearOrder ι] in
theorem possible_mem (ha : Flush X a) : Zone.reach X a p q i d ∈ possible X p q d := by
  have hl : lower X a i ∈ insert 0 (univ.image X.height) := (mem_sort _).mp (Scene.lower_mem X a i)
  obtain ⟨t,ht,hu⟩ := upper_mem ha i
  cases d
  · exact mem_insert_of_mem (mem_image.mpr ⟨_,hl,rfl⟩)
  · rcases le_total q (upper X a i) with h|h
    · exact mem_insert.mpr (Or.inl (by simp [Zone.reach,Zone.extent,min_eq_left h]))
    · exact mem_insert_of_mem (mem_image.mpr ⟨_,ht,by
        rw [Zone.reach,min_eq_right h,hu]; rfl⟩)
  · rcases le_total (lower X a i) p with h|h
    · exact mem_insert.mpr (Or.inl (by simp [Zone.reach,Zone.extent,max_eq_left h]))
    · exact mem_insert_of_mem (mem_image.mpr ⟨_,hl,by
        simp [Zone.forward,Zone.origin,Zone.reach,max_eq_right h]⟩)
  · exact mem_insert_of_mem (mem_image.mpr ⟨_,ht,by
      simp [Zone.forward,Zone.origin,Zone.reach,hu]⟩)

namespace Matrix
variable (V : Finset ℚ) (roof : ℚ)

def levels := (V.image level).filter (fun n => pow2 n ≤ roof)

def parity (b : Bool) :=
  ((levels V roof).filter (fun n => decide (n%2 = 0) = b)).sort (· ≥ ·)

theorem steps (b : Bool) (hr : 0 ≤ roof) : Steps roof roof (parity V roof b) := by
  let S := (levels V roof).filter (fun n => decide (n%2 = 0) = b)
  refine ⟨?_,le_rfl,hr,?_⟩
  · have hh := (S.pairwise_sort (· ≥ ·)).and (List.nodup_iff_pairwise_ne.mp
      (S.sort_nodup (· ≥ ·)))
    refine List.Pairwise.imp_of_mem ?_ hh
    intro i j hi hj he
    have hi' := (mem_filter.mp ((mem_sort _).mp hi)).2
    have hj' := (mem_filter.mp ((mem_sort _).mp hj)).2
    obtain ⟨ha,hb⟩ := he
    cases b <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hi' hj' <;> omega
  · intro i hi
    have hm := (mem_filter.mp ((mem_sort _).mp hi)).1
    exact ⟨(mem_filter.mp hm).2,min_le_right _ _⟩

theorem parity_sum (g : ℤ → ℚ) :
    ((parity V roof true).map g).sum + ((parity V roof false).map g).sum =
      ∑ n ∈ levels V roof, g n := by
  simp only [parity,← List.sum_toFinset g (sort_nodup _ _),sort_toFinset,
    decide_eq_true_eq,decide_eq_false_iff_not]
  exact sum_filter_add_sum_filter_not _ _ _

end Matrix
end SAP.Quantitative.Trim
