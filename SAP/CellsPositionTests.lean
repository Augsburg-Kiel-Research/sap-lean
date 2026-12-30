/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionPlans

@[expose] public section

/-! The two families of position tests. The first uses the minimum
residual, the second the actual inward address. Neither choice is an
input to the search. -/
namespace SAP.Position
open Finset
open Tiny (level pow2 inward)
open Quantitative.Cutoff (shortCutoff)

theorem power_sub (x : ℤ) (d : ℕ) :
    pow2 (x-d) = unit d * pow2 x := by
  rw [pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0),zpow_natCast,unit,one_div,
    inv_pow,div_eq_mul_inv,mul_comm]
  rfl

theorem shift_power (x : ℤ) (d : ℕ) :
    unit d * pow2 (x+d) = pow2 x := by rw [← power_sub,add_sub_cancel_right]

theorem address_band {s h : ℚ} {b : ℝ} (hs : 0 < s) (hh : shortCutoff*s ≤ h)
    (hb : (unit 3210:ℝ)*h ≤ b) (hu : b+h ≤ s) :
    ∃ c : Bool, ∃ j : ℤ, level s-7000 ≤ j ∧ j ≤ level s+7000 ∧
      j%6440 = (((if c then 3220 else 0)+6432:ℤ)%6440) ∧
      (unit 6432:ℝ)*pow2 j ≤ b ∧ b+h ≤ 2*pow2 j := by
  have hh' : 0 < h := (mul_pos (unit_pos 3701) hs).trans_le hh
  have hp := mul_pos (Rat.cast_pos (K := ℝ) |>.mpr (unit_pos 3210))
    (Rat.cast_pos (K := ℝ) |>.mpr hh')
  obtain ⟨k,hl,hr⟩ := exists_mem_Ico_zpow (hp.trans_le hb) (by norm_num : (1:ℝ) < 2)
  have hk : (pow2 k:ℝ) ≤ b := by simpa [pow2] using hl
  have hk' : b < (pow2 (k+1):ℝ) := by simpa [pow2] using hr
  have lo : level s-6911 ≤ k := by
    have le : pow2 (level s-6911) ≤ unit 3210*h := by
      rw [show (6911:ℤ) = ((3210+3701:ℕ):ℤ) by rfl,power_sub,unit_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (Tiny.bracket hs).1 (unit_pos 3701).le).trans hh)
          (unit_pos 3210).le
    have h₁ := Rat.cast_le (K := ℝ) |>.mpr le
    rw [Rat.cast_mul] at h₁
    have h₂ := Tiny.mono.lt_iff_lt.mp (Rat.cast_lt.mp ((h₁.trans hb).trans_lt hk'))
    omega
  have high : k ≤ level s := by
    have he := hk.trans ((le_add_of_nonneg_right (Rat.cast_pos.mpr hh').le).trans hu)
    have h := (Rat.cast_le.mp he).trans_lt (Tiny.bracket hs).2
    rw [← Tiny.succ] at h
    have := Tiny.mono.lt_iff_lt.mp h
    omega
  let t := 3220 * (k/3220)
  let c := decide (k/3220%2 = 1)
  have ht : t ≤ k ∧ k+1 ≤ t+3220 := by unfold t; omega
  refine ⟨c,t+6432,by omega,by omega,?_,?_,?_⟩
  · unfold c t
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  · have he := Rat.cast_le (K := ℝ) |>.mpr (Tiny.mono.monotone ht.1)
    have hf := Rat.cast_le (K := ℝ) |>.mpr (shift_power t 6432).le
    rw [Rat.cast_mul] at hf
    exact hf.trans (he.trans hk)
  · have he : b ≤ (pow2 (t+3220):ℝ) :=
      hk'.le.trans (Rat.cast_le.mpr (Tiny.mono.monotone ht.2))
    have hg : h ≤ (pow2 (t+6430):ℝ) := by
      have hh := Rat.cast_le (K := ℝ) |>.mpr (shift_power (t+3220) 3210).ge
      rw [Rat.cast_mul,show t+3220+(3210:ℕ) = t+6430 by omega] at hh
      exact le_of_mul_le_mul_left ((hb.trans he).trans hh) (Rat.cast_pos.mpr (unit_pos 3210))
    have h₁ := Rat.cast_le (K := ℝ) |>.mpr
      (Tiny.mono.monotone (show t+3220 ≤ t+6432 by omega))
    have h₂ := Rat.cast_le (K := ℝ) |>.mpr
      (Tiny.mono.monotone (show t+6430 ≤ t+6432 by omega))
    linarith only [he,hg,h₁,h₂]

variable {ι : Type} [DecidableEq ι] (P : Classes ι) (y : ι → ℝ) (D : ι → Bool)

open scoped Classical in
noncomputable def awayNames := P.J.filter fun i =>
  shortCutoff*P.room i ≤ P.X.height i ∧
    (unit 4000:ℝ)*P.room i ≤ inward P.X y (D i) i

open scoped Classical in
noncomputable def extraNames (edge : Bool) := P.J.filter fun i =>
  shortCutoff*P.room i ≤ P.X.height i ∧ D i = edge ∧
    (unit 3210:ℝ)*P.X.height i ≤ inward P.X y edge i

variable {P y D} (ids : List ι) (all : ∀ i, i ∈ ids)
    (hy : P.X.Fits P.s y) (hs : Sides P y D)

include hy hs all in
theorem away_visible (i : ι) (hi : i ∈ awayNames P y D) :
    ∃ t : Bool × Fin 4004, Visible (awayPlan P.X ids t.1 t.2) P y D i := by
  obtain ⟨hj,hh,hb⟩ := mem_filter.mp hi
  have hn := (mem_filter.mp hj).1
  let j := level (P.room i)
  let c : Fin 4004 := ⟨(j%4004).toNat,by omega⟩
  have h := Tiny.bracket ((P.X.pos i).trans_le (Classes.room_bounds hy hn).1)
  refine ⟨(D i,c),hj,rfl,hh,pow2 j,?_,?_,?_⟩
  · exact contains P.X ids all rfl hn (by unfold j; omega) (by unfold j; omega) (D i)
      4000 4004 c.val (by decide) (by decide) (by change j%4004 = ((j%4004).toNat:ℤ); omega)
  · exact (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr h.1)
      (Rat.cast_pos.mpr (unit_pos 4000)).le).trans hb
  · apply (hs.range i hn).trans
    exact_mod_cast h.2.le

include hy hs all in
theorem extra_visible (edge : Bool) (i : ι) (hi : i ∈ extraNames P y D edge) :
    ∃ c, Visible (extraPlan P.X ids edge c) P y D i := by
  obtain ⟨hj,hh,he,hb⟩ := mem_filter.mp hi
  have hn := (mem_filter.mp hj).1
  have hu := hs.range i hn
  rw [he] at hu
  obtain ⟨c,j,h₁,h₂,hc,hl,hr⟩ := address_band
    ((P.X.pos i).trans_le (Classes.room_bounds hy hn).1) hh hb hu
  exact ⟨c,hj,he,hh,pow2 j,contains P.X ids all rfl hn h₁ h₂ edge 6432 6440 _
    (by decide) (by decide) hc,hl,hr⟩

end SAP.Position
