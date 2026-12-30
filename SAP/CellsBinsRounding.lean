/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsShape

@[expose] public section

/-! Polynomial lists for the rounded bottom of each explicit name and for the split of each tall task. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

def quantize (m : ℕ) (u : ℚ) (x : ℝ) : ℕ := ⌊x / (u/m:ℚ)⌋₊

theorem quantize_spec {m : ℕ} {u : ℚ} {x : ℝ} (hm : 0 < m)
    (hx : 0 ≤ x) (hu : x ≤ u) :
    let k := quantize m u x
    k ≤ m ∧ k*((u/m:ℚ):ℝ) ≤ x ∧ x ≤ (k+1:ℝ)*((u/m:ℚ):ℝ) := by
  by_cases hv : u = 0
  · have he : x = 0 := le_antisymm (by simpa [hv] using hu) hx
    simp [quantize,he,hv]
  have hp := lt_of_le_of_ne (hx.trans hu) (by exact_mod_cast (Ne.symm hv))
  have he : (0:ℝ) < (u/m:ℚ) := by rw [Rat.cast_div,Rat.cast_natCast]; positivity
  have hs : (m:ℝ)*((u/m:ℚ):ℝ) = u := by rw [Rat.cast_div,Rat.cast_natCast]; field_simp
  have hl := Nat.floor_le (div_nonneg hx he.le)
  have hh := Nat.lt_floor_add_one (x/((u/m:ℚ):ℝ))
  have hk := (le_div_iff₀ he).mp hl
  have h := (mul_le_mul_iff_left₀ he).mp (hk.trans (hu.trans_eq hs.symm))
  exact ⟨by unfold quantize; exact_mod_cast h,hk,((div_lt_iff₀ he).mp hh).le⟩

def step (u : ℚ) (k : ℕ) : ℚ := (k+2)*(u/2^154)
def pad (u : ℚ) (x : ℝ) := step u (quantize (2^154) u x)
def split (u : ℚ) (k : ℕ) : ℚ :=
  max (u/2^96) (min ((1-1/2^154)*u) (k*(u/2^250)))
def clamp (u : ℚ) (x : ℝ) := split u (quantize (2^250) u x)

structure Padded (u : ℚ) (x : ℝ) (v : ℚ) : Prop where
  code : ∃ k ≤ 2^154, v = step u k
  lower : x+δ*u ≤ v
  upper : (v:ℝ) ≤ x+2*δ*u

theorem pad_spec {u : ℚ} {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) :
    Padded u x (pad u x) := by
  obtain ⟨hk,hl,hr⟩ := quantize_spec (m := 2^154) (by decide) hx hu
  refine ⟨⟨_,hk,rfl⟩,?_,?_⟩
  all_goals
    unfold pad step δ
    push_cast at hl hr ⊢
    linarith only [hl,hr]

structure Clamped (s : ℚ) (x : ℝ) (w : ℚ) : Prop where
  code : ∃ k ≤ 2^250, w = split s k
  lo : small*s ≤ w
  hi : (w:ℝ) ≤ (1-δ)*s
  old : (1-2*δ)*x ≤ w
  new : (w:ℝ) ≤ x ∨ (w:ℝ) = small*(s:ℝ)

theorem clamp_spec {s : ℚ} {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) :
    Clamped s x (clamp s x) := by
  obtain ⟨hk,hl,hr⟩ := quantize_spec (m := 2^250) (by decide) hx hs
  refine ⟨⟨_,hk,rfl⟩,?_,?_,?_,?_⟩
  all_goals simp only [clamp,split,δ,small]; push_cast at hl hr ⊢
  · exact le_max_of_le_left (by linarith only)
  · exact max_le (by linarith only [hx,hs]) (min_le_left _ _)
  · by_cases h : x ≤ (s:ℝ)/2^96
    · exact le_max_of_le_left (by linarith only [hx,h])
    · exact le_max_of_le_right (le_min (by linarith only [hx,hs]) (by linarith only [hx,h,hr]))
  · rcases max_choice ((s:ℝ)/2^96) (min ((1-1/2^154)*(s:ℝ))
      ((quantize (2^250) s x:ℝ)*(s/2^250))) with h|h
    · right; exact h.trans (by ring)
    · left; exact h.trans_le (min_le_of_right_le (by linarith only [hl]))

variable {ι : Type} (P : Classes ι) (y : ι → ℝ) (a : Bool)
def rounded (A : ι) := clamp (P.residual A) (clearance P.X y a A)
def widths (A : ι) : ℝ := rounded P y a A

variable {P y a} {A : ι}

theorem rounded_spec (hy : P.X.Fits P.s y) (hA : A ∈ P.H) :
    Clamped (P.residual A) (clearance P.X y a A) (rounded P y a A) := by
  have h := (Classes.mem_tall hA).1
  apply clamp_spec
  · exact (inward_fits hy a).bottom A h
  · have ht := (inward_fits hy (!a)).bottom A h
    change 0 ≤ clearance P.X y (!a) A at ht
    linarith only [ht,Price.widths P y a A]

end
end SAP.Quantitative.Saturation
