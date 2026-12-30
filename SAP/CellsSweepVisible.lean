/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepEvent

@[expose] public section

/-! Visible floor lists have constant size. Disjoint intervals with bottoms below the next threshold have distinct bucket indices. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def cutoff (a : ℕ) (g : ℤ) := level a g / 2^1000

def visible (T : Schedule X m) (L : Scene ι) (t : ℕ) (x y : ℚ) :=
  L.F.filter fun j => Here T j t ∧ x ≤ X.height j ∧ L.u j < y

theorem floor_injective {x y : ℚ} (h : L.Feasible X R) (hx : 0 < x) :
    Set.InjOn (fun j => ⌊L.bottom j / x⌋₊) ↑(L.visible T t x y) := by
  intro j hj k hk he
  by_contra hn
  obtain ⟨hj,hj',hjx,_⟩ := mem_filter.mp hj
  obtain ⟨hk,hk',hkx,_⟩ := mem_filter.mp hk
  have far {i j : ι} (hi : i ∈ L.F) (hij : L.bottom i+x ≤ L.bottom j) :
      ⌊L.bottom i / x⌋₊ < ⌊L.bottom j / x⌋₊ := by
    have hu := Nat.floor_le (div_nonneg (h.body i hi).1 hx.le)
    exact Nat.succ_le_iff.mp (Nat.le_floor (by
      push_cast
      apply (le_div_iff₀ hx).mpr
      linarith only [(le_div_iff₀ hx).mp hu,hij]))
  rcases h.stack _ hj _ hk hn (hj'.meet hk') with hs|hs
  · exact (far hj ((add_le_add_right hjx _).trans hs)).ne he
  exact (far hk ((add_le_add_right hkx _).trans hs)).ne' he

theorem count_visible {x y : ℚ} (h : L.Physical X R) (hx : 0 < x)
    (n : ℕ) (hy : y ≤ n*x) : (L.visible T t x y).card ≤ n := by
  let f (i : ι) := ⌊L.bottom i / x⌋₊
  have hh : (L.visible T t x y).image f ⊆ range n := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hi,_,_,hu⟩ := mem_filter.mp hi
    have hu' := ((h.walls _ hi).2.1.trans_lt hu).trans_le hy
    exact mem_range.mpr (Nat.floor_lt (div_nonneg (h.body i hi).1 hx.le) |>.mpr
      ((div_lt_iff₀ hx).mpr hu'))
  rw [← card_image_of_injOn (floor_injective h.toFeasible hx)]
  exact (card_le_card hh).trans_eq (card_range _)

def volume (n : ℕ) := (2:ℕ)^n
abbrev budget : ℕ := volume (2448*Cutoff.n+1000)

theorem cutoff_pos (a : ℕ) (g : ℤ) : 0 < cutoff a g :=
  div_pos (positive _) (by norm_num)

theorem ratio_aux (x : ℤ) (n : ℕ) :
    pow2 (x + (n:ℤ) - 1000) = (volume n:ℚ) * (pow2 x / 2^1000) := by
  rw [volume,pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_natCast]
  rw [show (2:ℚ)^(1000:ℤ) = 2^1000 from zpow_natCast _ 1000,pow2,
    Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,mul_comm ((2:ℚ)^n)]

theorem cutoff_ratio (a : ℕ) (g : ℤ) :
    level a (g+1) = budget * cutoff a g := by
  have shift : 8*first a (g+1) = 8*first a g + ((2448*Cutoff.n+1000:ℕ):ℤ) - 1000 := by
    unfold first
    push_cast
    ring
  exact (congrArg pow2 shift).trans (ratio_aux _ _)

theorem visible_bound (T : Schedule X m) (h : L.Physical X R) (t a : ℕ) (g : ℤ) :
    (L.visible T t (cutoff a g) (level a (g+1))).card ≤ budget :=
  count_visible h (cutoff_pos _ _) _ (cutoff_ratio _ _).le

end Scene
end SAP.Quantitative.Saturation
