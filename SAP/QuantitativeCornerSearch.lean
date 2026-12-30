/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeCornerTable

@[expose] public section

/-!
# One-sided search for fixed rows and a fixed explicit placement

The profile dissection and the independent dyadic band trials give
two feasible outputs. The better one retains all explicit profit
and gains at least 1/4096 of the offered profit. The offered subfamily
is used only in the proof.
-/
namespace SAP.Quantitative.Rows.Profile.Corners
open Finset Dissection Cells
attribute [local irreducible] choose

variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (rows a : Answer ι)

def candidates := univ.filter (fun i => X.height i ≤ width X rows i ∧ i ∉ a.tasks ∧
  ∀ j ∈ a.tasks, X.Meet i j → a.addr j + X.height j ≤ base X rows i)

def search := combine a (choose X rows (candidates X rows a)) (base X rows)

variable {X rows a} {s : Finset ι}

theorem feasible (ha : X.Valid a) (hu : s ⊆ candidates X rows a) (hv : Legal (OK X rows) s) :
    X.Valid (combine a s (base X rows)) ∧
    X.value (combine a s (base X rows)).tasks = X.value a.tasks + X.value s := by
  apply combine_valid (lo := base X rows) (w := X.height) ha
  · constructor
    · exact fun i _ => Rat.cast_nonneg.mpr (sub_nonneg.mpr (Bands.width_upper X rows i))
    · intro i hi
      have hh := (mem_filter.mp (hu hi)).2.1
      rw [← Rat.cast_add,Rat.cast_le,base]
      linarith only [hh]
    · intro i hi j hj ne hm
      rw [← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le,base,base]
      rcases hv i hi j hj ne hm with h | h <;> unfold slackLeft at h
      · right; linarith only [h]
      · left; linarith only [h]
  · intro i hi
    have hh := (mem_filter.mp (hu hi)).2.2
    exact ⟨i,⟨hh.1,fun j hj he => Or.inr (hh.2 j hj he)⟩,le_rfl,le_rfl⟩

omit [Fintype ι] in
theorem legal (ho : Bands.Offered X rows a s)
    (hv : X.Valid (combine a s (base X rows))) : Legal (OK X rows) s := by
  intro i hi j hj ne hm
  have he := hv.sep i (mem_union_right _ hi) j (mem_union_right _ hj) ne hm
  simp only [combine,ite_eq_right (disjoint_right.mp ho.1 hi),
    ite_eq_right (disjoint_right.mp ho.1 hj),← Rat.cast_add,Rat.cast_le,base] at he
  unfold slackLeft
  rcases he with h | h
  · right; linarith only [h]
  · left; linarith only [h]

theorem search_valid (rows : Answer ι) (ha : X.Valid a) : X.Valid (search X rows a) := by
  obtain ⟨hu,hv,_⟩ := choose_spec X rows (candidates X rows a)
  exact (feasible ha hu hv).1

theorem search_bound (ha : X.Valid a) (h : Load X rows s) (ho : Bands.Offered X rows a s)
    (hv : X.Valid (combine a s (base X rows))) :
    X.value a.tasks + X.value s ≤ X.value (search X rows a).tasks := by
  obtain ⟨hu,hw,hb⟩ := choose_spec X rows (candidates X rows a)
  rw [search,(feasible ha hu hw).2]
  exact add_le_add_right (hb s (fun i hi =>
    mem_filter.mpr ⟨mem_univ _,h.height hi,disjoint_right.mp ho.1 hi,ho.2 i hi⟩)
    (legal ho hv)) _

end SAP.Quantitative.Rows.Profile.Corners

namespace SAP.Quantitative.Rows.Bands
open Profile.Corners Cells
attribute [local irreducible] weak search

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X : Instance ι} {m : ℕ}
    (T : Schedule X m) (rows a : Answer ι)

def weakSearch := X.better (weak T rows a) (search X rows a)

variable {a rows} {s : Finset ι}

theorem weakSearch_valid (rows : Answer ι) (ha : X.Valid a) : X.Valid (weakSearch T rows a) := by
  unfold weakSearch Instance.better
  split
  · exact search_valid rows ha
  · exact (weak_spec T rows a ha).1

theorem weakSearch_bound (ha : X.Valid a) (h : Load X rows s) (ho : Offered X rows a s) :
    X.value a.tasks + X.value s/4096 ≤ X.value (weakSearch T rows a).tasks := by
  have hh := one_sided T ha h ho (search X rows a) (by
    intro u hu hv _
    linarith only [search_bound ha (h.restrict hu) (ho.restrict hu) hv,X.value_nonneg u])
  unfold weakSearch Instance.better
  split
  next hle => rwa [max_eq_right hle] at hh
  next hle => rwa [max_eq_left (le_of_not_ge hle)] at hh

end SAP.Quantitative.Rows.Bands
