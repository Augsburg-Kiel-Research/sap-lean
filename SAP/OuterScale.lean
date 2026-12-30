/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterChoice

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

structure Geometry (P : Classes ι) (y : ι → ℝ) : Prop where
  fits : P.X.Fits P.s y
  pos : 0 < P.τ
  gap : 2*P.r < P.d
  room : 2*P.r < P.X.capacity
  large : P.d + P.r ≤ P.X.capacity
  small : 2^3206 * P.τ < shortCutoff

theorem short_unit : shortCutoff ≤ 1 :=
  (Position.unit_anti (Nat.zero_le 3701)).trans (by norm_num [Position.unit])

theorem four : (4:ℚ)*2^1600 ≤ 2^3206 := by
  rw [show (4:ℚ) = 2^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem close_factor : (2:ℚ)^3206 * Position.unit 3210 < 1/2 := by
  rw [show 3210 = 3206+4 by rfl,Position.unit_add,← mul_assoc,Position.unit,← mul_pow]
  norm_num [Position.unit]

omit [DecidableEq ι] in
theorem Geometry.unit (g : Geometry P y) : P.τ ≤ 1 :=
  (le_mul_of_one_le_left g.pos.le (one_le_pow₀ (by norm_num))).trans (g.small.le.trans short_unit)

omit [DecidableEq ι] in
theorem Geometry.tight (g : Geometry P y) : P.τ * 2^1600 ≤ 1 := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
    (by decide : 1600 ≤ 3206)) g.pos.le).trans (g.small.le.trans short_unit)

omit [DecidableEq ι] in
theorem Geometry.side (g : Geometry P y) (hi : i ∈ P.S) :
    2^3206 * P.X.height i < shortCutoff * P.room i := by
  obtain ⟨hn,h⟩ := mem_filter.mp hi
  have hp := (P.X.pos i).trans_le (Classes.room_bounds g.fits hn).1
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity))
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right g.small hp

omit [DecidableEq ι] in
theorem Geometry.bound (g : Geometry P y) (hi : i ∈ P.S) :
    2^3206 * P.X.height i < P.r := by
  have hr := Classes.room_bounds g.fits (mem_filter.mp hi).1
  exact (g.side hi).trans_le ((mul_le_of_le_one_left ((P.X.pos i).le.trans hr.1) short_unit).trans hr.2)

omit [DecidableEq ι] in
theorem Geometry.guard (g : Geometry P y) {t : ℚ} (hw : watch P j t) (ha : P.X.Active i t)
    (hi : i ∈ P.S) (hj : j ∈ P.J) (hl : shortCutoff * P.room j ≤ P.X.height j) :
    2^3206 * P.X.height i < P.X.height j :=
  (g.side hi).trans_le ((mul_le_mul_of_nonneg_left (hw.2 hj i (mem_filter.mp hi).1 ha)
    (Position.unit_pos 3701).le).trans hl)

end SAP.Outer
