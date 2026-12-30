/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepScene

@[expose] public section

/-! Agreement of the rational name test with the geometric scale. Both strict and weak endpoints are checked. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def scene : Scene ι where
  a := Q.a
  H := Q.H
  F := Q.F
  main := Q.room
  band := Q.band
  bottom := Q.bottom
  edge j := (1+1/2^146/2)*Q.X.height j
  v := Q.v
  u := Q.u
  κ := 1/2^39
  query := true

variable {Q} {A i j : ι} {x : ℚ}

theorem agrees (Q : View ι) (A j : ι) :
    Q.scene.Pair Q.X A j ↔ Q.Pair A j := by
  apply and_congr_right
  intro _
  change (1-1/2^39)*Q.r A ≤ Q.X.height j ↔ _
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem signal (Q : View ι) (i : ι) (p : ι → Prop) (q : ι → ι → Prop) :
    Q.scene.Low Q.X i p q ↔
      (∃ A, Q.Touch i A ∧ p A) ∨ ∃ A j, Q.Common i A j ∧ q A j := by
  constructor
  · rintro ⟨A,hA,hM,h⟩
    rcases h with h|⟨j,hj,hij,hp,h⟩
    · exact .inl ⟨A,⟨hA,hM⟩,h⟩
    exact .inr ⟨A,j,⟨⟨hA,hM⟩,⟨hj,hij⟩,(Q.agrees _ _).mp hp⟩,h⟩
  rintro (⟨A,hA,h⟩|⟨A,j,hj,h⟩)
  · exact ⟨A,hA.1,hA.2,.inl h⟩
  exact ⟨A,hj.1.1,hj.1.2,.inr ⟨j,hj.2.1.1,hj.2.1.2,(Q.agrees _ _).mpr hj.2.2,h⟩⟩

theorem finds (hi : Q.Near i) : Q.scene.Finds Q.X i x ↔ Q.first i < x := by
  rw [Scene.Finds,signal]
  constructor
  · rintro (⟨A,hA,h⟩|⟨A,j,hj,h⟩)
    · exact (first_le (scalar_tall hA)).trans_lt h
    · exact (first_le (scalar_pair hj)).trans_lt h
  intro h
  rcases first_witness hi with ⟨A,hA,e⟩|⟨A,j,hj,e⟩
  · exact .inl ⟨A,hA,e.trans_lt h⟩
  exact .inr ⟨A,j,hj,e.trans_lt h⟩

theorem qualifies (hi : Q.Near i) (j : ι) :
    Q.scene.Qualifies Q.X i j ↔ (1-θ)*Q.base i ≤ Q.h j := by
  have he (v : ℚ) : (1-1/2^146)*v ≤ Q.X.height j ↔ (1-θ)*v ≤ Q.h j := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  have hm {u v : ℚ} (h : u ≤ v) : (1-θ)*u ≤ (1-θ)*v :=
    mul_le_mul_of_nonneg_left (Rat.cast_le.mpr h) (by norm_num [θ])
  rw [Scene.Qualifies,signal]
  constructor
  · rintro (⟨A,hA,h⟩|⟨A,k,hk,h⟩)
    · exact (hm (base_le hA)).trans ((he _).mp h)
    · exact (hm ((Q.base_first i).trans (first_le (scalar_pair hk)))).trans ((he _).mp h)
  intro h
  rcases Q.base_witness i with hb|⟨A,hA,e⟩
  · rw [hb] at h
    rcases first_witness hi with ⟨A,hA,e⟩|⟨A,k,hk,e⟩
    · exact .inl ⟨A,hA,(he _).mpr ((hm ((band_bounds hA.1).2.trans_eq e)).trans h)⟩
    exact .inr ⟨A,k,hk,(he _).mpr ((hm e.le).trans h)⟩
  exact .inl ⟨A,hA,(he _).mpr ((hm e.le).trans h)⟩

theorem test (hi : Q.Near i) : Q.scene.Test Q.X i x ↔ Q.scale i < x := by
  rw [Scene.Test,finds hi]
  constructor
  · rintro (h|⟨_,⟨A,hA,hm,hv⟩,j,hj,hij,hu,hq⟩)
    · exact (Q.scale_first _).trans_lt h
    have h₁ := cap_le (show Q.Touch i A from ⟨hA,hm⟩)
    have h₂ := block_le (show Q.Qualifies i j from ⟨⟨hj,hij⟩,(qualifies hi j).mp hq⟩)
    exact max_lt (h₁.trans_lt hv) (h₂.trans_lt hu)
  intro h
  by_cases hm : Q.first i < x
  · exact .inl hm
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  obtain ⟨A,hA,e⟩ := (Q.cap_witness i).resolve_left (fun e => hm (e ▸ h₁))
  obtain ⟨j,hj,e'⟩ := (Q.block_witness i).resolve_left (fun e => hm (e ▸ h₂))
  exact .inr ⟨rfl,⟨A,hA.1,hA.2,e.trans_lt h₁⟩,j,hj.1.1,hj.1.2,e'.trans_lt h₂,
    (qualifies hi j).mpr hj.2⟩

end View
end
end SAP.Quantitative.Saturation
