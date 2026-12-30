/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSlot

@[expose] public section

/-! Each declared minimum is the actual least slot slack. Its witness is chosen at an input event, also when the minimum vanishes. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

theorem TallAt.eq (h : L.Feasible X R) (ha : L.TallAt T t A) (hb : L.TallAt T t B) :
    A = B := of_not_not fun ne => h.time _ ha.1 _ hb.1 ne (ha.2.meet hb.2)

theorem TallAt.least (h : L.Physical X R) (ha : L.TallAt T t A) :
    L.v A ≤ L.slack T R t := by
  have hh := (h.tall_min A ha.1).2.1
  unfold slack
  rcases least_cases T L R t (r X) with he|⟨B,hb,he⟩|⟨B,j,hp,he⟩
  · exact (hh.trans (h.tall A ha.1).2.2).trans_eq he.symm
  · rw [←he,←ha.eq h.toFeasible hb]; exact hh
  · obtain rfl := ha.eq h.toFeasible hp.1
    exact (h.lower _ ha.1 _ hp.2.1.1 hp.2.2).1.trans_eq he

theorem FloorAt.small (h : L.Physical X R) (hj : L.FloorAt T t j) :
    L.u j ≤ X.height j := by
  linarith only [h.thin hj.1,X.pos j]

theorem FloorAt.least (h : L.Physical X R) (hj : L.FloorAt T t j) :
    L.u j ≤ L.slack T R t := by
  unfold slack
  rcases least_cases T L R t (r X) with he|⟨A,ha,he⟩|⟨A,k,hp,he⟩
  · exact ((hj.small h).trans (h.top hj.1)).trans_eq he.symm
  · have hh := h.split j hj.1 A ha.1 (hj.2.meet ha.2)
    exact (hj.small h).trans (((le_add_of_nonneg_left (h.body _ hj.1).1).trans hh).trans
      ((h.tall _ ha.1).2.1.trans_eq he))
  · by_cases ej : j = k
    · subst k
      exact (h.lower _ hp.1.1 _ hj.1 hp.2.2).2.trans_eq he
    have hu := h.stack_bound hp.1.1 hj.1 hp.2.1.1 (hj.2.meet hp.1.2) hp.2.2.1 ej
      (hj.2.meet hp.2.1.2)
    exact ((hj.small h).trans (le_sub_iff_add_le.mpr hu)).trans_eq he

theorem Physical.tall_witness (T : Schedule X m) (h : L.Physical X R) (ha : A ∈ L.H) :
    ∃ t : Fin m, L.TallAt T t.val A ∧ L.slack T R t.val = L.v A := by
  rcases (h.tall_min _ ha).2.2 with he|⟨j,hj,hp,e⟩
  · let t : Fin m := ⟨_,(T.length A).trans_lt (T.ends _)⟩
    have hh : L.TallAt T t.val A := ⟨ha,le_rfl,T.length _⟩
    exact ⟨t,hh,le_antisymm (hh.bound.trans_eq he.symm) (hh.least h)⟩
  obtain ⟨t,hj',ha'⟩ := overlap T hp.1
  have hh : L.Paired T t.val A j := ⟨⟨ha,ha'⟩,⟨hj,hj'⟩,hp⟩
  exact ⟨t,hh.1,le_antisymm (hh.bound.trans_eq e) (hh.1.least h)⟩

theorem Physical.floor_witness (T : Schedule X m) (h : L.Physical X R) (hj : j ∈ L.F) :
    ∃ t : Fin m, L.FloorAt T t.val j ∧ L.slack T R t.val = L.u j ∧
      ∃ A, L.Paired T t.val A j ∧ r X A - X.height j = L.u j := by
  obtain ⟨_,A,ha,hp,e⟩ := h.floor_min _ hj
  obtain ⟨t,hj',ha'⟩ := overlap T hp.1
  have hh : L.Paired T t.val A j := ⟨⟨ha,ha'⟩,⟨hj,hj'⟩,hp⟩
  exact ⟨t,hh.2.1,le_antisymm (hh.bound.trans_eq e) (hh.2.1.least h),A,hh,e⟩

end Scene
end SAP.Quantitative.Saturation
