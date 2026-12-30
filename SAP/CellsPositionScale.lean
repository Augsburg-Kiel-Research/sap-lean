/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionRamp

@[expose] public section

/-! A common dyadic mesh for both position tests. Its fineness has to
serve the expansion margin and the relative-height test simultaneously. -/
namespace SAP.Position
open Quantitative.Cutoff Cells

def unit (j : ℕ) := (1/2:ℚ)^j

theorem unit_pos (j : ℕ) : 0 < unit j := pow_pos (by norm_num) _

theorem unit_anti : Antitone unit := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem unit_add (j l : ℕ) : unit (j+l) = unit j * unit l := pow_add _ _ _

theorem unit_mul (j l : ℕ) : unit (j*l) = (unit j)^l := pow_mul _ _ _

theorem e_unit : e = unit 150 := by norm_num [unit,e,n]

def grid : Tiny.Grid where
  n := 2^20000
  γ := unit 20000
  pos := unit_pos _
  small := (unit_anti (by decide : 5 ≤ 20000)).trans (by norm_num [unit])
  unit := by
    rw [unit,one_div,inv_pow,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))

theorem fine : grid.γ ≤ e := e_unit.symm ▸ (unit_anti (show 150 ≤ 20000 by decide))

theorem mesh_margin {R : Ramp} (ha : unit 6432 ≤ R.α) :
    128*grid.γ ≤ R.slope*shortCutoff := by
  have he : unit 155 = e/32 := by rw [e_unit]; norm_num [unit]
  have hl : grid.γ ≤ unit (7 + (155 + 6432 + 3701)) := unit_anti (by decide)
  rw [unit_add,unit_add,unit_add,he,show unit 7 = 1/128 by norm_num [unit]] at hl
  change _ ≤ e*R.α/32*unit 3701
  linarith only [hl,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha Ramp.epos.le) (unit_pos 3701).le]

theorem mesh_height : σ ≤ delta η * grid.γ^3 / 128 := by
  have hσ : σ ≤ unit (2000+20000*3) := unit_anti (by norm_num : 2000+20000*3 ≤ (2:ℕ)^223)
  have he : unit 2000 = 1/2^2000 := by rw [unit,one_div,one_div,inv_pow]
  rw [unit_add,unit_mul,he] at hσ
  have hd : 0 < delta η := delta_pos (by norm_num [η,e,n]) (by norm_num [η,e,n])
  have hl : 1/2^2000 ≤ delta η/128 := Tiny.tiny_limit.trans (by
    linarith only [mul_le_mul_of_nonneg_left (show e^3 ≤ 1/2 by norm_num [e,n]) hd.le])
  apply hσ.trans
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hl (pow_pos (unit_pos 20000) 3).le

theorem relative : delta η ≤ e^2 := (delta_le_cube _).trans (by norm_num [η,e,n])

theorem distance (s : ℚ) (hs : 0 < s) {b : ℝ} {c : grid.Cell}
    (loc : grid.Location s b c) :
    Tiny.level s - 40005 ≤ c.1 ∧ c.1 ≤ Tiny.level s := by
  obtain ⟨hl,hu⟩ := Tiny.bracket hs
  constructor
  · apply Tiny.mono.le_iff_le.mp
    have he : Tiny.pow2 (Tiny.level s - 40005) = Tiny.pow2 (Tiny.level s)*grid.γ^2/32 := by
      have hh : unit 40005 = unit 20000^2/32 := by
        rw [show 40005 = 20000*2+5 by rfl,unit_add,unit_mul,
          show unit 5 = 1/32 by norm_num [unit]]
        ring
      rw [Tiny.pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0)]
      change Tiny.pow2 (Tiny.level s) / (2:ℚ)^(40005:ℤ) = _
      rw [show (2:ℚ)^(40005:ℤ) = 2^40005 from zpow_natCast _ 40005,div_eq_mul_inv,
        ← inv_pow,← one_div,← unit,hh]
      change _ = _ * unit 20000^2/32
      ring
    rw [he]
    apply le_trans _ loc.scale
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg grid.γ)]
  · by_contra! h
    have := Tiny.mono.monotone (show Tiny.level s + 1 ≤ c.1 by omega)
    rw [Tiny.succ] at this
    exact hu.not_ge (this.trans loc.bound)

end SAP.Position
