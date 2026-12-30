/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsObstacle

@[expose] public section

/-! A single reserve interval available throughout the lifetime of a task with a retained neighbor. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

structure Free (i : ι) (d : Bool) (x y : ℝ) : Prop where
  room : ∀ A, Q.Touch i A → y ≤ Q.available d A
  clear : d = Q.a → ∀ j, Q.Sees i j → y ≤ Q.bottom j ∨ Q.edge j ≤ x

structure Receiver (i : ι) (d : Bool) (x : ℝ) : Prop where
  low : ρ*Q.scale i ≤ x
  high : x ≤ Q.scale i
  free : Q.Free i d (x - ρ*Q.scale i) (x + ρ*Q.scale i)

variable {Q} {A i j : ι}

theorem floor_lower (h : Q.Touch i A) :
    (1-3*δ)*Q.base i ≤ Q.available Q.a A := by
  rw [available,ite_eq_left rfl]
  exact (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (base_le h))
    (by norm_num [δ] : 0 ≤ 1-3*δ)).trans (room_lower h.1)

theorem reserve_ceiling (hi : Q.Near i) (hn : ¬Q.Narrow i) :
    Q.Receiver i (!Q.a) (δ^2*Q.scale i/64) := by
  have hp := scale_pos hi
  refine ⟨?_,?_,⟨?_,fun h => False.elim (by cases hh : Q.a <;> simp [hh] at h)⟩⟩
  · unfold ρ δ; linarith only [hp]
  · unfold δ; linarith only [hp]
  intro A h
  have he : (!Q.a) ≠ Q.a := by cases Q.a <;> decide
  rw [available,ite_eq_right he]
  apply le_trans _ (cover_lower h.1)
  unfold Narrow δ at hn
  unfold ρ δ
  linarith only [hp,hn,Rat.cast_le (K := ℝ) |>.mpr (cap_le h)]

theorem reserve_low (hi : Q.Near i) (hn : ¬∃ j, Q.Obstructs i j) :
    Q.Receiver i Q.a (3*δ*Q.scale i/16) := by
  have hp := scale_pos hi
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · unfold ρ δ; linarith only [hp]
  · unfold δ; linarith only [hp]
  · intro A h
    apply le_trans _ (floor_lower h)
    have hl := base_lower hi
    unfold small at hl
    unfold ρ δ
    linarith only [hp,hl,Rat.cast_le (K := ℝ) |>.mpr (Q.scale_first i)]
  intro _ j hj
  by_cases hh : δ*Q.scale i/4 ≤ Q.bottom j
  · left; unfold ρ δ; unfold δ at hh; linarith only [hp,hh]
  · have hh' : Q.edge j ≤ δ*Q.scale i/8 :=
      le_of_not_gt fun h => hn ⟨j,hj,lt_of_not_ge hh,h⟩
    right; unfold ρ δ; unfold δ at hh'; linarith only [hp,hh']

theorem reserve_high (hr : 2*Q.P.r < Q.X.capacity) (hi : Q.Near i)
    (hn : Q.Narrow i) (hj : Q.Obstructs i j) :
    Q.Receiver i Q.a ((1-θ/4)*Q.base i) := by
  have hp := scale_pos hi
  have hl := base_lower hi
  have hb := Rat.cast_le (K := ℝ) |>.mpr (Q.base_first i)
  rw [←scale_eq hr hi hn hj] at hl hb
  unfold small at hl
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · unfold ρ θ; linarith only [hp,hl]
  · unfold θ; linarith only [hp,hb]
  · intro A h
    apply le_trans _ (floor_lower h)
    unfold ρ δ θ
    linarith only [hp,hl]
  intro _ k hk
  rcases far_floor hr hi hn hj hk with h|h
  · left; unfold θ at h; unfold ρ θ; linarith only [hp,hl,h]
  · right; unfold θ at h; unfold ρ θ; linarith only [hp,hl,h]

theorem receiver (hr : 2*Q.P.r < Q.X.capacity) (hi : Q.Near i) :
    ∃ d x, Q.Receiver i d x := by
  by_cases hn : Q.Narrow i
  · by_cases h : ∃ j, Q.Obstructs i j
    · obtain ⟨j,hj⟩ := h
      exact ⟨_,_,reserve_high hr hi hn hj⟩
    exact ⟨_,_,reserve_low hi h⟩
  exact ⟨_,_,reserve_ceiling hi hn⟩

end View
end
end SAP.Quantitative.Saturation
