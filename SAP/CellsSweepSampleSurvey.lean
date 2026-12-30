/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSurvey

@[expose] public section

/-! An explicit path induces bounded-height query records at each pair of boundary cuts. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def marks (T : Schedule X m) (L : Scene ι) (t : ℕ) (x : ℚ) :=
  L.H.filter fun A => Here T A t ∧ L.v A < x

def answers (T : Schedule X m) (L : Scene ι) (R : ℚ) (l u : ℕ) (j : ι) :=
  (j,Reply.nearest l u (max l (T.first j)) (L.Qualifier T R j),
    Reply.nearest l u (min u (T.last j)) (L.Qualifier T R j))

variable [DecidableEq ι]

def border (T : Schedule X m) (L : Scene ι) (l u a : ℕ) (g : ℤ) :=
  L.visible T l (cutoff a g) (level a g) ∪ L.visible T u (cutoff a g) (level a g)

def survey (T : Schedule X m) (L : Scene ι) (R : ℚ) (l u a : ℕ) (g : ℤ) : Survey ι where
  tall := L.marks T l (level a g) ∪ L.marks T u (level a g)
  floor := (L.border T l u a g).image (L.answers T R l u)

variable (T L R) (l u a : ℕ) (g : ℤ)

theorem survey_correct : (L.survey T R l u a g).Sound T L R l u a g := by
  constructor
  · intro A hA
    rcases mem_union.mp hA with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    rcases mem_union.mp hj with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2.2⟩
  · intro A hA he hv
    exact mem_union.mpr (he.border.imp (fun h => mem_filter.mpr ⟨hA,h,hv⟩)
      (fun h => mem_filter.mpr ⟨hA,h,hv⟩))
  · intro j hj he hh hu
    have hm : j ∈ L.border T l u a g :=
      mem_union.mpr (he.border.imp (fun h => mem_filter.mpr ⟨hj,h,hh,hu⟩)
        (fun h => mem_filter.mpr ⟨hj,h,hh,hu⟩))
    exact ⟨_,mem_image_of_mem (L.answers T R l u) hm,rfl⟩
  · intro q hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact Reply.correct _ _ _ _
  intro q hq
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  exact Reply.correct _ _ _ _

variable {L R}

omit [DecidableEq ι] in
theorem marks_size (h : L.Feasible X R) (t : ℕ) (x : ℚ) :
    (L.marks T t x).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro A hA B hB
  have ha := mem_filter.mp hA
  have hb := mem_filter.mp hB
  exact TallAt.eq (T := T) (t := t) h ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩

omit [DecidableEq ι] in
theorem inherited_size (h : L.Physical X R) (t : ℕ) :
    (L.visible T t (cutoff a g) (level a g)).card ≤ 2^1000 := by
  apply count_visible h (cutoff_pos _ _)
  rw [cutoff,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (mul_div_cancel₀ _ (by positivity : (2:ℚ)^1000 ≠ 0)).symm

theorem survey_size (h : L.Physical X R) :
    (L.survey T R l u a g).tall.card ≤ 2 ∧
    (L.survey T R l u a g).floor.card ≤ 2^1000+2^1000 :=
  ⟨(card_union_le _ _).trans (Nat.add_le_add (marks_size T h.toFeasible l _)
    (marks_size T h.toFeasible u _)), card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (inherited_size T a g h l) (inherited_size T a g h u)))⟩

end Scene
end SAP.Quantitative.Saturation
