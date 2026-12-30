/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerTrial
public import SAP.CellsSweepSolve

@[expose] public section

/-!
The no-query sweep uses the surviving minimum as its exact scale.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
set_option exponentiation.threshold 2048

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}

theorem test (hi : i ∈ Q.S) (x : ℚ) :
    U.scene.Test Q.X i x ↔ U.size i < x := by
  constructor
  · intro h
    rcases h with ⟨A,hA,hm,h⟩|⟨h,_⟩
    · rcases h with h|⟨j,hj,hij,hp,h⟩
      · exact ((Q.M_le U.G i).trans (Data.s_upper hA hm)).trans_lt h
      exact (Data.M_at (Q := Q) (i := i) (F := U.G) (A := A) (j := j)
        ⟨hA,hj,hm,hij,hp⟩).trans_lt h
    contradiction
  intro h
  left
  rcases Q.M_witness U.G i with he|⟨A,j,⟨ha,hj,hm,hn,hp⟩,he⟩
  · obtain ⟨A,ha,hm,he'⟩ := Data.attainedS hi
    exact ⟨A,ha,hm,.inl ((he'.trans he.symm).trans_lt h)⟩
  exact ⟨A,ha,hm,.inr ⟨j,hj,hn,hp,he.trans_lt h⟩⟩

theorem at_level (hi : i ∈ Q.S) (a : ℕ) :
    U.scene.Group Q.X a (Palette.rank a (U.size i)) i := by
  have hp := U.size_pos hi
  obtain ⟨h₁,h₂⟩ := Tiny.bounds a (Tiny.level (U.size i) / 8)
  obtain ⟨hl,hu⟩ := Tiny.bracket hp
  rw [← Tiny.succ] at hu
  rw [Scene.Group,U.test hi,U.test hi,Palette.rank,Scene.level,Scene.level]
  exact ⟨hu.trans_le (Tiny.mono.monotone (by omega)),
    not_lt.mpr ((Tiny.mono.monotone (by omega)).trans hl)⟩

theorem permit {Z : Rack} (hi : U.Good Z i) {p : Z.Id} (hp : p ∈ U.options Z i) :
    U.scene.Permit Q.X Z.a Z.g i (Z.slot p) := by
  have hg := U.at_level hi.1 Z.a
  rw [hi.2.2.1] at hg
  refine ⟨?_,?_,hg,(mem_filter.mp hp).2.1⟩
  · intro h
    exact Classes.distinct (mem_filter.mp (mem_filter.mp (Data.propsS hi.1).2.1).1).1
      (Data.propsH (Q := Q) h).1 rfl
  · intro h
    exact Outer.not_joint (Data.propsS hi.1).1 (Data.propsJ (Data.propsF (U.floor_sub h)).1).1

theorem scalar [Fintype ι] (hi : i ∈ Q.S) (R : ℚ) : U.size i ∈ Scene.scalars Q.X R := by
  rcases Q.M_witness U.G i with he|⟨A,j,_,he⟩
  · obtain ⟨A,_,_,he'⟩ := Data.attainedS hi
    rw [size,he,← he']
    exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem (Scene.r Q.X) (mem_univ A)))
  rw [size,← he]
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨(A,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩))

end Layout
end
end SAP.Quantitative.Owner
