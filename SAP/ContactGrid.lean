/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Positions

@[expose] public section

/-! Address anchors for the outer bands. Use a short arithmetic progression
relative to each input height rather than global powers. Its length
depends only on τ, even for arbitrarily small binary heights. -/
namespace SAP.Contact
open Explicit

def step (τ h : ℚ) := τ*h/2
def count (τ : ℚ) := ⌈2/τ^2⌉₊+2
def anchors (τ : ℚ) (H : List ℚ) :=
  0 :: H.flatMap fun h => (List.range (count τ)).map fun (k : ℕ) => k*step τ h
def positions (τ : ℚ) (H : List ℚ) (K : ℕ) := grid (anchors τ H) H K

theorem size (τ : ℚ) (H : List ℚ) (K : ℕ) :
    (positions τ H K).length = (H.length * count τ+1)*(H.length+1)^K := by
  simp only [positions,grid_length,anchors,List.length_cons,List.length_flatMap,List.length_map,
    List.length_range,List.map_const', List.sum_replicate_nat]

variable {τ h : ℚ} {H : List ℚ} {x y : ℝ}

theorem anchor (ht : 0 < τ) (hh : 0 < h) (hm : h ∈ H) (hy : 0 ≤ x)
    (hu : (τ:ℝ)*(x+h) ≤ h) :
    ∃ b ∈ anchors τ H, x+h < b ∧ (b:ℝ) ≤ x+h+step τ h := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr hh
  have hτ := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hs : (0:ℝ) < step τ h := Rat.cast_pos.mpr (by unfold step; positivity)
  let k := ⌊(x+h)/step τ h⌋₊
  have lh : (k:ℝ)*step τ h ≤ x+h :=
    (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (by positivity) hs.le))
  have uh : x+h < ((k:ℝ)+1)*step τ h :=
    (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have hk : (k:ℚ)*τ^2 ≤ 2 := by
    apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ hp
    unfold step at lh
    push_cast at lh
    linarith only [mul_le_mul_of_nonneg_left lh hτ.le,hu]
  have hi : k ≤ ⌈2/τ^2⌉₊ := by
    exact_mod_cast ((le_div_iff₀ (pow_pos ht 2)).mpr hk).trans (Nat.le_ceil _)
  refine ⟨((k+1:ℕ):ℚ)*step τ h,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨h,hm,List.mem_map.mpr ⟨k+1,List.mem_range.mpr (by unfold count; omega),rfl⟩⟩),?_,?_⟩
  · push_cast
    exact uh
  · push_cast
    linarith

theorem bridge (ht : 0 < τ) (hh : 0 < h) (hm : h ∈ H) (hy : 0 ≤ x)
    (hu : (τ:ℝ)*(x+h) ≤ h) (gap : x+h < (1-(τ:ℝ)/2)*y) (le : x+h ≤ y) :
    ∃ b ∈ anchors τ H, x+h ≤ b ∧ (b:ℝ) ≤ y := by
  obtain ⟨b,hb,h₁,h₂⟩ := anchor ht hh hm hy hu
  refine ⟨b,hb,h₁.le,?_⟩
  unfold step at h₂
  push_cast at h₂
  have hp : (0:ℝ) < τ := Rat.cast_pos.mpr ht
  linarith only [h₂,gap,mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ y by linarith) hp.le]

theorem monotone {z : ℚ} {k l : ℕ} (h : k ≤ l) (hz : z ∈ positions τ H k) :
    z ∈ positions τ H l := by
  induction h with
  | refl => exact hz
  | step _ ih => exact mem_step.mpr (Or.inl ih)

end SAP.Contact
