/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerDensity

@[expose] public section

/-!
Every positive address is covered by a contracted mesh cell.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
set_option exponentiation.threshold 2048

theorem covering (z : ℚ) (hz : 0 < z) :
    ∃ c : Saturation.mesh.Cell, Saturation.mesh.left c ≤ z ∧ z < Saturation.mesh.right c := by
  let t := 1-3*Saturation.mesh.γ
  have ht : 0 < t := by unfold t; linarith only [Saturation.mesh.small]
  let k := level (z/t)
  obtain ⟨hl,hu⟩ := bracket (div_pos hz ht)
  have he : t*pow2 k ≤ z := (le_div_iff₀' ht).mp hl
  have hf : z < t*pow2 (k+1) := (div_lt_iff₀' ht).mp (by simpa only [k,succ] using hu)
  rw [succ] at hf
  let j := ⌊(z-t*pow2 k)/Saturation.mesh.width k⌋₊
  have hw := Saturation.mesh.width_pos k
  have h₁ : (j:ℚ)*Saturation.mesh.width k ≤ z-t*pow2 k :=
    (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr he) hw.le))
  have h₂ : z-t*pow2 k < ((j:ℚ)+1)*Saturation.mesh.width k :=
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  have h₃ : (↑Saturation.mesh.n+1)*Saturation.mesh.width k = t*pow2 k := Saturation.mesh.total k
  have hj : j < Saturation.mesh.n+1 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by
      linarith only [h₁,hf,h₃] : (j:ℚ)*Saturation.mesh.width k < (↑Saturation.mesh.n+1)*Saturation.mesh.width k) hw.le)
  refine ⟨(k,⟨j,hj⟩),?_⟩
  change t*pow2 k + j*Saturation.mesh.width k ≤ z ∧ z < t*pow2 k+j*Saturation.mesh.width k+Saturation.mesh.width k
  constructor <;> linarith only [h₁,h₂]

theorem mesh_bounds (p : Saturation.mesh.Cell) :
    pow2 p.1/2 ≤ Saturation.mesh.left p ∧ Saturation.mesh.right p ≤ 2*pow2 p.1 ∧
    Saturation.mesh.width p.1 ≤ Saturation.mesh.γ*pow2 p.1 := by
  obtain ⟨hl,hu⟩ := Saturation.mesh.band p
  rw [succ] at hu
  have he : 1/2 ≤ 1-3*Saturation.mesh.γ := by linarith only [Saturation.mesh.small]
  have hf : 1-3*Saturation.mesh.γ ≤ 1 := by linarith only [Saturation.mesh.pos]
  refine ⟨?_,hu.trans (mul_le_of_le_one_left (by linarith only [positive p.1]) hf),?_⟩
  · rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith only [he]) (positive _).le).trans hl
  exact mul_le_of_le_one_left (Saturation.mesh.step_pos _).le (Saturation.mesh.ratio_high.trans hf)

theorem threshold (k : ℤ) : (1/2^1344)*pow2 k ≤ Cells.delta accuracy * Saturation.mesh.width k := by
  have threshold : (1:ℚ)/2^1344 ≤ Cells.delta accuracy * Saturation.mesh.γ / 2 := by
    rw [Cells.delta_eq]
    norm_num [Saturation.mesh,accuracy]
  have hd : 0 < Cells.delta accuracy := Cells.delta_pos (by norm_num [accuracy])
    (by norm_num [accuracy])
  refine (mul_le_mul_of_nonneg_right threshold (positive k).le).trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Saturation.mesh.ratio_low
    (Saturation.mesh.step_pos k).le) hd.le
  unfold Grid.width
  unfold Grid.step at h ⊢
  linarith only [h]

end
end SAP.Quantitative.Owner
