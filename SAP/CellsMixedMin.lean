/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionPath
public import SAP.QuantitativeFlush
public import SAP.QuantitativeSlack

@[expose] public section

/-!
# Lifetime minima for the two outer bands

The Boolean value false denotes the floor throughout. A tall task
controls both edges. A medium task controls only its own edge.
Its lifetime slack is measured in the two-row family before rounding.
-/
namespace SAP.Mixed
open Finset Quantitative

variable {ι : Type} (P : Classes ι) (rows : Answer ι)

def side (j : ι) := decide (rows.addr j ≠ 0)
def minimum (j : ι) := min P.r (Rows.width P.X rows j)
def controllers (edge : Bool) (i : ι) :=
  rows.tasks.filter fun j => P.X.Meet i j ∧ side rows j = edge

def edgeMin (edge : Bool) (i : ι) :=
  (insert (P.room i) ((controllers P rows edge i).image (minimum P rows))).min'
    (insert_nonempty _ _)

def z (i : ι) := max (edgeMin P rows false i) (edgeMin P rows true i)

def tiny := P.S.filter fun i => P.X.height i ≤ (1/2^2000:ℚ)*z P rows i

def exceptional (D : ι → Bool) (edge : Bool) :=
  P.S.filter fun i => D i = edge ∧ (1/2^2000:ℚ)*z P rows i < P.X.height i

theorem at_room (edge : Bool) (i : ι) : edgeMin P rows edge i ≤ P.room i :=
  min'_le _ _ (mem_insert_self _ _)

theorem at_controller {i j : ι} {edge : Bool} (hj : j ∈ rows.tasks) (hm : P.X.Meet i j)
    (he : side rows j = edge) : edgeMin P rows edge i ≤ minimum P rows j :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hj,hm,he⟩)))

theorem attained (edge : Bool) (i : ι) :
    edgeMin P rows edge i = P.room i ∨
    ∃ j ∈ rows.tasks, P.X.Meet i j ∧ side rows j = edge ∧ edgeMin P rows edge i = minimum P rows j := by
  rcases mem_insert.mp (min'_mem _ (insert_nonempty (P.room i)
    ((controllers P rows edge i).image (minimum P rows)))) with h|h
  · exact Or.inl h
  · obtain ⟨j,hj,h⟩ := mem_image.mp h
    obtain ⟨hj,hm,hs⟩ := mem_filter.mp hj
    exact Or.inr ⟨j,hj,hm,hs,h.symm⟩

theorem below_z (edge : Bool) (i : ι) : edgeMin P rows edge i ≤ z P rows i := by
  cases edge
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem maximizing (i : ι) : ∃ edge, edgeMin P rows edge i = z P rows i := by
  rcases max_choice (edgeMin P rows false i) (edgeMin P rows true i) with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

theorem z_room (i : ι) : z P rows i ≤ P.room i :=
  max_le (at_room P rows false i) (at_room P rows true i)

theorem exceptional_test {D : ι → Bool} {edge : Bool} {i : ι}
    (hi : i ∈ exceptional P rows D edge) : (1/2^2000:ℚ)*edgeMin P rows edge i < P.X.height i :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (below_z P rows edge i) (by positivity))
    (mem_filter.mp hi).2.2

theorem value (D : ι → Bool) :
    P.X.value (tiny P rows) + P.X.value (exceptional P rows D false) +
      P.X.value (exceptional P rows D true) = P.X.value P.S := by
  unfold Instance.value tiny exceptional
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases D i <;> simp <;> split <;> rename_i hh
  all_goals first | rw [ite_eq_right (not_lt.mpr hh),add_zero] | rw [ite_eq_left (lt_of_not_ge hh),zero_add]

end SAP.Mixed
