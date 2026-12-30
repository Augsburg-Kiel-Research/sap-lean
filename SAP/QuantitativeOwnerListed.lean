/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerMenu

@[expose] public section

/-!
The easy and owner samples both occur in the explicit path alphabet.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι] {Q : Data ι} {c : Paint}

theorem Layout.listed (U : Layout Q c) (R : ℚ)
    (ht : ∀ A, U.rise A = lid U.d (Q.r A) (Q.v U.G A) ∨ U.rise A ∈ lifts Q.X R)
    (hf : ∀ j, U.fall j = U.d * Q.u j ∨ U.fall j ∈ lifts Q.X R) :
    U.scene.Listed (menu Q.X R U.d) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro A _
    have hv : Q.v U.G A ∈ Saturation.Scene.scalars Q.X R := by
      rcases Q.v_witness U.G A with e|⟨j,_,_,e⟩
      · rw [e]
        exact residual_mem Q R A
      · rw [← e]
        exact slack_mem Q R A j
    refine mem_biUnion.mpr ⟨_,hv,?_⟩
    by_cases h : Q.major A
    · apply mem_insert_of_mem
      refine mem_image.mpr ⟨_,mem_insert.mpr (ht A),?_⟩
      simp only [Saturation.Scene.tall,Layout.scene,U.main_major h]
      rfl
    · apply mem_insert.mpr
      exact .inl (by simp only [Saturation.Scene.tall,Layout.scene,U.main_minor h]; rfl)
  · intro j hj
    have hu : Q.u j ∈ Saturation.Scene.scalars Q.X R := by
      obtain ⟨A,_,_,e⟩ := Data.u_witness (Data.propsF (U.floor_sub hj)).1
      rw [← e]
      exact slack_mem Q R A j
    exact mem_biUnion.mpr ⟨_,hu,mem_image.mpr ⟨_,mem_insert.mpr (hf j),rfl⟩⟩

theorem basic_listed (Q : Data ι) (c : Paint) (R : ℚ) :
    (basic Q c).scene.Listed (menu Q.X R (49/100)) :=
  (basic Q c).listed R (fun _ => .inl rfl) (fun _ => .inl rfl)

theorem Event.listed (E : Event Q c) (R : ℚ) :
    E.layout.scene.Listed (menu Q.X R (8/100)) := by
  apply E.layout.listed
  · intro A
    rcases E.rise_cases A with he|⟨i,h,he⟩
    · exact .inl he
    · exact .inr (show E.rise A ∈ lifts Q.X R from he ▸ lift_mem R E h.ask.1)
  · intro j
    rcases E.fall_cases j with he|⟨k,h,he⟩
    · exact .inl he
    · exact .inr (show E.fall j ∈ lifts Q.X R from he ▸ lift_mem R E h.ask.1)

end
end SAP.Quantitative.Owner
