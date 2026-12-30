/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Dyadic

@[expose] public section

namespace SAP.Tiny
open Quantitative.Cutoff

structure Grid where
  n : ℕ
  γ : ℚ
  pos : 0 < γ
  small : γ ≤ 1/32
  unit : n * γ = 1

def trial : Grid := ⟨n,e,by norm_num [e,n],by norm_num [e,n],by norm_num [e,n]⟩

namespace Grid
variable (G : Grid)

/-- Reserve at least γs/2 at both edges. At zero residual height every
index represents the same split. -/
def split (s : ℚ) (j : Fin (2*G.n+1)) := j.val * (G.γ*s/2)

def offered (s : ℚ) (j : Fin (2*G.n+1)) :=
  G.γ*s/2 ≤ G.split s j ∧ G.γ*s/2 ≤ s - G.split s j

instance (s : ℚ) (j : Fin (2*G.n+1)) : Decidable (G.offered s j) := by
  unfold offered; infer_instance

theorem rounded {s : ℚ} {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ s) :
    ∃ j, G.offered s j ∧ (1-2*(G.γ:ℝ))*u ≤ G.split s j ∧
      (1-2*(G.γ:ℝ))*((s:ℝ)-u) ≤ (s:ℝ) - G.split s j := by
  have hg : (0:ℝ) < G.γ := by exact_mod_cast G.pos
  have hl : (G.γ:ℝ) ≤ 1/32 := by simpa using Rat.cast_le (K := ℝ) |>.mpr G.small
  rcases (hu.trans hv).eq_or_lt with he | hs
  · have hs' : s = 0 := by exact_mod_cast he.symm
    rw [hs',Rat.cast_zero] at hv
    have e' := le_antisymm hv hu
    exact ⟨⟨0,by omega⟩,by simp [offered,split,hs',e']⟩
  let a := (G.γ:ℝ)*s/2
  let z := (1-2*(G.γ:ℝ))*u+2*a
  have ha : 0 < a := by unfold a; positivity
  have h₀ : 2*a ≤ z := le_add_of_nonneg_left (mul_nonneg (by linarith) hu)
  have h₁ : z ≤ s - 2*a := by
    unfold z a
    linarith only [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 1-2*G.γ by linarith)]
  have he : (2*(G.n:ℝ))*a = s := by
    have h : (G.n:ℝ)*G.γ = 1 := by exact_mod_cast G.unit
    unfold a
    linarith only [congrArg (· * (s:ℝ)) h]
  let i := ⌊z/a⌋₊
  have l : (i:ℝ)*a ≤ z := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg
    (by linarith : 0 ≤ z) ha.le))
  have r : z < ((i:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (z/a))
  have hi : i ≤ 2*G.n := by
    have : (i:ℝ) ≤ 2*(G.n:ℝ) := le_of_mul_le_mul_right (by linarith) ha
    exact_mod_cast this
  let j : Fin (2*G.n+1) := ⟨i,by omega⟩
  have ej : (G.split s j:ℝ) = i*a := by simp [split,j,a]
  have low : (G.γ:ℝ)*s/2 ≤ G.split s j := by rw [ej]; change a ≤ _; linarith
  have high : (G.γ:ℝ)*s/2 ≤ s - (G.split s j:ℝ) := by rw [ej]; change a ≤ _; linarith
  refine ⟨j,⟨by exact_mod_cast low,by exact_mod_cast high⟩,?_,?_⟩
  · rw [ej]; unfold z at r; linarith
  · rw [ej]; unfold z a at l; unfold a; linarith only [l,mul_pos hg hs]

end Grid
end SAP.Tiny
