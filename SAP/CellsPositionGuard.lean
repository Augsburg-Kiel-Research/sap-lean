/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionAssign

@[expose] public section

/-! A group uses exactly the two strips between successive guard values.
Every split of a higher mark leaves both strips free. -/
namespace SAP.Position
open Finset
open Tiny (group first level pow2)

def seam (a : ℕ) (g : ℤ) := 256*first a g-40006
def guard (A : Plan) (r : ℚ) (a : ℕ) (g : ℤ) := min r (A.bend (pow2 (seam a g)))

variable {A : Plan} {r : ℚ} {a : ℕ} {g : ℤ} {p : Place}

theorem guard_le (A : Plan) (r : ℚ) (a : ℕ) (g : ℤ) : guard A r a g ≤ r := min_le_left _ _

theorem guard_mono (A : Plan) (r : ℚ) (a : ℕ) (g : ℤ) :
    guard A r a g ≤ guard A r a (g+1) := by
  apply min_le_min le_rfl (A.mono.monotone (Tiny.mono.monotone _))
  have := Tiny.first_mono a (show g ≤ g+1 by omega)
  unfold seam
  omega

theorem guards (A : Plan) (hp : p ∈ palette r a g) :
    guard A r a g ≤ A.bend (grid.left p.2) ∧
      A.bend (grid.right p.2) ≤ guard A r a (g+1) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (member.mp hp).1
  constructor
  · apply (min_le_right _ _).trans
    apply A.mono.monotone
    apply le_trans _ (grid.band p.2).1
    have hh := Tiny.mono.monotone (show seam a g+1 ≤ p.2.1 by unfold seam; omega)
    rw [Tiny.succ] at hh
    linarith only [hh,Tiny.positive p.2.1,
      mul_le_mul_of_nonneg_right grid.small (Tiny.positive p.2.1).le]
  · apply le_min
    · exact (A.ceiling ((Ramp.left_nonneg p.2).trans (Ramp.ordered p.2).le)).trans (member.mp hp).2
    · apply A.mono.monotone
      apply (grid.band p.2).2.trans
      exact (mul_le_of_le_one_left (Tiny.positive _).le
        (by linarith [grid.pos])).trans
        (Tiny.mono.monotone (show p.2.1+1 ≤ seam a (g+1) by unfold seam; omega))

theorem guard_mark (A : Plan) (r : ℚ) (a : ℕ) {s : ℚ} (hs : 0 < s) :
    guard A r a (group a (bucket s)) ≤ grid.γ*s/2 := by
  let k := seam a (group a (bucket s))
  have h := (Tiny.bounds a (bucket s)).1
  have hk : k+20001 ≤ level s := by unfold k seam bucket at *; omega
  have he : pow2 k = grid.γ*pow2 (k+20001)/2 := by
    rw [pow2,pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),
      show (2:ℚ)^(20001:ℤ) = 2^20000 * 2 from
        (zpow_natCast (2:ℚ) 20001).trans (pow_succ 2 20000)]
    have he : grid.γ*(2:ℚ)^20000 = 1 := by
      rw [mul_comm]
      simpa only [grid,Nat.cast_pow,Nat.cast_ofNat] using grid.unit
    rw [← mul_assoc,← mul_assoc,mul_right_comm grid.γ,he]
    ring
  apply (min_le_right _ _).trans
  apply (A.ceiling (Tiny.positive k).le).trans
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Tiny.mono.monotone hk).trans (Tiny.bracket hs).1) grid.pos.le) (by norm_num)

end SAP.Position
