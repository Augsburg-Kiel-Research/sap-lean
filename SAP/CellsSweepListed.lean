/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepMenu

@[expose] public section

/-! The two rounded lists cover all explicit choices required by the geometric comparison. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

variable [Fintype ι] (R : ℚ)

omit [DecidableEq ι] in
theorem scalar_tall_mem (A : ι) : Q.r A ∈ Scene.scalars Q.X R :=
  mem_insert_of_mem (mem_union_left _ (mem_image_of_mem (Scene.r Q.X) (mem_univ A)))

omit [DecidableEq ι] in
theorem scalar_pair_mem (A j : ι) : Q.r A - Q.X.height j ∈ Scene.scalars Q.X R :=
  mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨(A,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩))

theorem scalar_v_mem (A : ι) : Q.v A ∈ Scene.scalars Q.X R := by
  rcases Q.v_witness A with he|⟨j,_,_,he⟩
  · exact he.symm ▸ Q.scalar_tall_mem R A
  exact he ▸ Q.scalar_pair_mem R A j

theorem scalar_u_mem {j : ι} (hj : j ∈ Q.F) : Q.u j ∈ Scene.scalars Q.X R := by
  obtain ⟨A,_,_,he⟩ := u_witness hj
  exact he ▸ Q.scalar_pair_mem R A j

omit [Fintype ι] in
theorem tall_mem {A : ι} (hA : A ∈ Q.H) :
    Q.scene.tall A ∈ Scene.tallCodes (Q.r A) (Q.v A) := by
  change Scene.Tall.mk (Q.room A) (Q.band A) (Q.v A) ∈ _
  rcases Q.labels A with hs|hs|hs
  · obtain ⟨k,hk,e⟩ := (cover_pad hA hs).code
    refine mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨k,
      mem_range.mpr (Nat.lt_succ_iff.mpr hk),?_⟩))
    rw [room,e,(major_room hs).1]
  · have hh : Q.band A = Q.r A / 2^96 := by
      have := (minor_room hs).1
      unfold small at this
      apply Rat.cast_injective (α := ℝ)
      rw [this]
      push_cast
      ring
    rw [(minor_room hs).2,hh]
    exact mem_insert_self _ _
  obtain ⟨k,hk,e⟩ := (normal_spec hA).code
  refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨k,
    mem_range.mpr (Nat.lt_succ_iff.mpr hk),?_⟩))
  rw [(plain_room hs).2,(plain_room hs).1,e]

omit [Fintype ι] in
theorem floor_mem {j : ι} (hj : j ∈ Q.F) :
    Q.scene.floor j ∈ Scene.floorCodes (Q.X.height j) (Q.u j) := by
  obtain ⟨k,hk,e⟩ := (bottom_pad hj).code
  exact mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_iff.mpr hk),
    congrArg (fun z => Scene.Floor.mk z _ _) e.symm⟩

theorem listed : Q.scene.Listed (Scene.menu Q.X R) :=
  ⟨rfl,rfl,fun A hA => mem_biUnion.mpr ⟨_,Q.scalar_v_mem R A,Q.tall_mem hA⟩,
    fun _ hj => mem_biUnion.mpr ⟨_,Q.scalar_u_mem R hj,Q.floor_mem hj⟩⟩

end View
end
end SAP.Quantitative.Saturation
