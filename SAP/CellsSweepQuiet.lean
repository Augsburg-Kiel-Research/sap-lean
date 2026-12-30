/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSolo

@[expose] public section

/-! An interval without a tall task carries no payment. Its entire projected trace is determined by the two cuts. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


structure Quiet (T : Schedule X m) (L : Scene ι) (l v : ℕ) : Prop where
  range : l < v ∧ v ≤ m
  absent : ∀ t, l ≤ t → t < v → ∀ A, ¬L.TallAt T t A

def blank (X : Instance ι) (R : ℚ) (l v : ℕ) (p b : Fence ι) (t : ℕ) : Frame ι :=
  ⟨t,if l=t then p.previous else none,none,if t+1=v then b.following else none,R,∅,carry X (R+1) p b⟩

namespace Quiet
variable {T : Schedule X m} {M : Menu ι} {R : ℚ}
    (h : L.Quiet T l v) (hs : Sample T R M L w)
include h
omit [DecidableEq ι] in
theorem meter (hl : l ≤ t) (hu : t < v) : L.meter T R t = none := by
  rw [Scene.meter,ite_eq_right]
  rintro ⟨i,hi⟩
  exact h.absent _ hl hu i (mem_filter.mp hi)

omit [DecidableEq ι] in
theorem gap_slack (hl : l ≤ t) (hu : t < v) : L.slack T R t = R := by
  rcases least_cases T L R t (r X) with he|⟨A,ha,_⟩|⟨A,j,hp,_⟩
  · exact he
  · exact False.elim (h.absent _ hl hu _ ha)
  exact False.elim (h.absent _ hl hu _ hp.1)

include hs

omit [DecidableEq ι] in
theorem mute : L.Mute T R (R+1) w l (v-1) := by
  obtain ⟨hl,hu⟩ := h.range
  refine ⟨by omega,?_,?_⟩
  · rintro j _ _ t ht ht' ⟨⟨A,hA⟩,_⟩
    exact h.absent _ ht (by omega) _ hA
  intro j hj _
  by_contra! h'
  obtain ⟨_,_,A,hp,_⟩ := hs.witnesses.floor _ hj
  exact h.absent _ h'.1 (by omega) _ hp.1

theorem none_paid : L.earnings X w l v = 0 := by
  apply sum_eq_zero
  intro t ht
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  have he : L.paid w t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro i hi
    obtain ⟨hi',hwi⟩ := mem_filter.mp hi
    subst t
    rcases mem_union.mp hi' with hi|hi
    · exact h.absent _ hl hu _ ⟨hi,(hs.witnesses.tall _ hi).1⟩
    obtain ⟨_,_,A,hp,_⟩ := hs.witnesses.floor _ hi
    exact h.absent _ hl hu _ hp.1
  rw [he]; simp [Instance.value]

theorem blank_eq (hl : l ≤ t) (hu : t < v) :
    blank X R l v (L.gate T R w x l) (L.gate T R w x v) t = L.projection T R w x t := by
  have ha : (L.projection T R w x t).tall = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro d hd
    obtain ⟨i,hi,_⟩ := projection_tall.mp hd
    exact h.absent _ hl hu _ hi
  have hf : carry X (R+1) (L.gate T R w x l) (L.gate T R w x v) =
      (L.projection T R w x t).floor := by
    have hh := h.mute hs
    have e : v-1+1 = v := by omega
    ext f
    have hm := hh.carries (x := x) (f := f) hs.witnesses hl (Nat.le_sub_one_of_lt hu)
    rw [sideLoad,e] at hm
    rw [hm,and_iff_left_iff_imp]
    intro hf
    obtain ⟨j,hj,_,_,rfl⟩ := projection_floor.mp hf
    exact (hs.physical.top hj).trans_lt (lt_add_one _)
  have he : (if l=t then (L.gate T R w x l).previous else none) = L.prior T R t := by
    split
    next he => subst t; rfl
    next he =>
      rw [prior,ite_eq_right (by omega),h.meter (by omega : l ≤ t-1) (by omega)]
  have he' : (if t+1=v then (L.gate T R w x v).following else none) = L.meter T R (t+1) := by
    split
    next he => subst v; rfl
    next he => rw [h.meter (by omega : l ≤ t+1) (by omega)]
  rw [blank,he,he',hf,←ha]
  have e := h.meter (R := R) hl hu
  rw [←e]
  conv_lhs => arg 5; rw [← h.gap_slack (R := R) hl hu]
  rfl

end Quiet

end Scene
end SAP.Quantitative.Saturation
