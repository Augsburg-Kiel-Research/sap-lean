/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerProjection

@[expose] public section

/-! # The low- and high-degree pieces of each increment -/

namespace SAP.Lower.Cube
open Function Finset
noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L]

def piece (f : Cube L → ℝ) (S : Finset L) (i : L) (P : ℕ → Prop) [DecidablePred P] :=
  part i true (fun a => if P (degree a) then truncate f (insert i S) a else 0)

theorem piece_l2 (f : Cube L → ℝ) (S : Finset L) (i : L)
    (P : ℕ → Prop) [DecidablePred P] (h : ℕ) (hp : ∀ n, P n → h ≤ n) :
    (expect fun y => poly (piece f S i P) y ^ 2) ≤ influence h f i := by
  unfold piece influence
  rw [part_l2,sum_filter]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a i = true
  · by_cases hb : P (degree a)
    · simp only [ha,hb,hp _ hb,and_self,ite_true,truncate]
      split <;> simp [sq_nonneg]
    · simp [ha,hb]
      split <;> positivity
  · simp [ha]

theorem diff_l2 (f : Cube L → ℝ) (S : Finset L) (i : L) :
    (expect fun y => diff f S i y ^ 2) ≤ influence 0 f i :=
  piece_l2 f S i (fun _ => True) 0 (fun _ _ => Nat.zero_le _)

theorem piece_split (f : Cube L → ℝ) (S : Finset L) (i : L) (h : ℕ) (y : Cube L) :
    diff f S i y =
      poly (piece f S i (· ≤ h)) y + poly (piece f S i (h < ·)) y := by
  unfold diff piece
  rw [part_value,part_value,part_value,←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases le_or_gt (degree a) h with ha|ha
  · simp [ha,not_lt.mpr ha]
  · simp [ha,not_le.mpr ha]

theorem piece_l4 (f : Cube L → ℝ) (S : Finset L) (i : L) (h : ℕ) :
    (expect fun y => poly (piece f S i (· ≤ h)) y ^ 4) ≤
      (4^h * influence 0 f i)^2 := by
  have he : ∀ a, piece f S i (· ≤ h) a ≠ 0 → degree a ≤ h := by
    intro a ha
    unfold piece part at ha
    split at ha
    · rename_i hi
      dsimp only at ha
      split at ha
      · rename_i hl
        rw [update_degree i a hi] at hl
        omega
      · contradiction
    · contradiction
  refine (hypercontractive _ h he).trans ?_
  apply pow_le_pow_left₀
  · rw [poly_l2]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (piece_l2 f S i _ 0 (fun _ _ => Nat.zero_le _)) (by positivity)

end
end SAP.Lower.Cube
