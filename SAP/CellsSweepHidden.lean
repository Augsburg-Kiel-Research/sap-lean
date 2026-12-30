/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepVisible

@[expose] public section

/-! An omitted inherited floor body cannot affect a new placement, a pair, the current palette or the qualification test. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

variable {a : ℕ} {g : ℤ}

set_option exponentiation.threshold 2048

theorem cutoff_below (a : ℕ) (g : ℤ) :
    2*cutoff a g ≤ level a g / 2^154 := by
  have hh : 0 < level a g := positive _
  unfold cutoff
  linarith only [hh]

theorem cutoff_palette {p : Cell} (hp : p ∈ Palette.palette R a g) :
    2*cutoff a g ≤ mesh.left p.2 := by
  have hm := Tiny.mono.monotone (mem_Ico.mp (Palette.member.mp hp).1).1
  have he : pow2 (8*first a g-905) = level a g / 2^905 := by
    rw [pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0),
      show (2:ℚ)^(905:ℤ) = 2^905 from zpow_natCast _ 905]
    rfl
  rw [he] at hm
  have hl := (mesh.band p.2).1
  rw [show mesh.γ = 1/2^450 from rfl] at hl
  have hh : 0 < level a g := positive _
  unfold cutoff
  linarith only [hm,hl,hh]

theorem hidden_clear (h : L.Physical X R) (hj : j ∈ L.F) (hs : X.height j < cutoff a g) :
    L.edge j < level a g / 2^154 ∧
    ∀ p ∈ Palette.palette R a g, L.edge j ≤ mesh.left p.2 := by
  have hh := (h.walls _ hj).2.2.trans_lt (mul_lt_mul_of_pos_left hs (by norm_num : (0:ℚ) < 2))
  exact ⟨hh.trans_le (cutoff_below _ _),fun _ hp => hh.le.trans (cutoff_palette hp)⟩

theorem hidden_tall (h : L.Physical X R) (hj : j ∈ L.F) (hs : X.height j < cutoff a g)
    (ha : A ∈ L.H) (hv : level a g ≤ L.v A) :
    L.bottom j + X.height j ≤ L.main A :=
  (h.body _ hj).2.2.trans ((hidden_clear h hj hs).1.le.trans
    ((div_le_div_of_nonneg_right hv (by norm_num)).trans (h.clear _ ha).1))

theorem hidden_floor (h : L.Physical X R) (hj : j ∈ L.F) (hs : X.height j < cutoff a g)
    (hk : k ∈ L.F) (hu : level a g ≤ L.u k) :
    L.bottom j + X.height j ≤ L.bottom k :=
  (h.body _ hj).2.2.trans ((hidden_clear h hj hs).1.le.trans
    ((div_le_div_of_nonneg_right hu (by norm_num)).trans (h.walls _ hk).1))

theorem hidden_pair (h : L.Physical X R) (hs : X.height j < cutoff a g)
    (hl : level a g ≤ L.slack T R t) (ha : L.TallAt T t A) : ¬L.Pair X A j := by
  intro hp
  have hh : 0 < level a g := positive _
  have hu : level a g ≤ r X A := hl.trans ha.bound
  have hk := mul_le_mul_of_nonneg_right h.narrow.2 (hh.le.trans hu)
  unfold cutoff at hs
  linarith only [hp.2,hk,hu,hs,hh]

theorem hidden_qualifier (h : L.Physical X R) (hs : X.height j < cutoff a g)
    (hl : level a g ≤ L.slack T R t) : ¬L.Qualifier T R j t := by
  intro hp
  have hh : 0 < level a g := positive _
  have hr := hh.le.trans (hl.trans (least_top _ _ _ _ _))
  have hu := (h.width_bounds T hr t).1
  unfold cutoff at hs
  linarith only [hh,hl,hp.2,hu,hs]

theorem hidden_old (h : L.Physical X R) (hj : j ∈ L.F) (hs : X.height j < cutoff a g) :
    L.u j < level a g := by
  have hh : 0 < level a g := positive _
  unfold cutoff at hs
  linarith only [hh,h.thin hj,hs]

end Scene
end SAP.Quantitative.Saturation
