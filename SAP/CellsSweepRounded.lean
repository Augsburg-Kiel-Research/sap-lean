/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepGeometry
public import SAP.CellsSweepPermits

@[expose] public section

/-! The geometric comparison supplies a feasible scene for every retained sample. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

theorem feasible (hr : 2*Q.P.r < Q.X.capacity) : Q.scene.Feasible Q.X Q.P.r := by
  constructor
  · intro A hA
    have hm : A ∈ Q.H := hA
    have hb := (band_bounds hm).1
    have h₀ := (propsH hm).2.2.1
    have h₁ := room_lower hm
    have h₂ := cover_lower hm
    unfold small at hb
    unfold δ at h₁ h₂
    exact ⟨Rat.cast_nonneg (K := ℝ) |>.mp (by
      change 0 ≤ (Q.room A:ℝ)
      linarith only [h₁,hb,h₀]),Rat.cast_le (K := ℝ) |>.mp (by
      change (Q.room A:ℝ) ≤ Q.r A
      linarith only [h₂,Q.room_sum A,v_nonneg hm]),(propsH hm).2.2.2⟩
  · exact fun _ h _ h' => Classes.tall_separated Q.hy hr (propsH (Q := Q) h).1 (propsH (Q := Q) h').1
  · intro j hj
    have h : j ∈ Q.F := hj
    obtain ⟨A,hA,hp,_⟩ := u_witness h
    have hr : j ∈ Q.P.rest := (mem_filter.mp (mem_filter.mp (propsF h).2.1).1).1
    exact ⟨fun he => Classes.distinct hr (propsH (Q := Q) he).1 rfl,A,hA,hp.1⟩
  · intro j hj
    have h : j ∈ Q.F := hj
    have hh := (bottom_bounds h).2.2
    have he : (Q.scene.edge j:ℝ) = Q.edge j := by
      change (((1+1/2^146/2)*Q.X.height j:ℚ):ℝ) = _
      push_cast
      rfl
    have h₀ := (mul_nonneg (by norm_num [δ] : 0 ≤ δ)
      ((ranges h).1.trans (ranges h).2.1)).trans (bottom_bounds h).1
    exact ⟨Rat.cast_nonneg.mp h₀,top_limit h,Rat.cast_le (K := ℝ) |>.mp
      (by rw [Rat.cast_add,he]; exact hh)⟩
  · intro j hj k hk he hm
    have h₁ : j ∈ Q.F := hj
    have h₂ : k ∈ Q.F := hk
    rcases le_total (Q.h j) (Q.h k) with h|h
    · left
      apply Rat.cast_le (K := ℝ) |>.mp
      rw [Rat.cast_add]
      exact (bottom_bounds h₁).2.2.trans (simultaneous h₁ h₂ he hm h)
    right
    apply Rat.cast_le (K := ℝ) |>.mp
    rw [Rat.cast_add]
    exact (bottom_bounds h₂).2.2.trans (simultaneous h₂ h₁ he.symm (Q.X.meet_symm hm) h)
  · intro j hj A hA hm
    apply Rat.cast_le (K := ℝ) |>.mp
    rw [Rat.cast_add]
    exact explicit (Q := Q) hA hj hm

end View
end
end SAP.Quantitative.Saturation
