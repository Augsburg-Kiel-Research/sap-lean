/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerDerivative

@[expose] public section

/-! # The expected cubic remainder for a revealed column -/

namespace SAP.Lower.Cube
open Function Finset
noncomputable section

theorem cubic_bound {d l r : ℝ} (hd : |d| ≤ 1) (he : d = l+r) :
    |d|^3 ≤ 2*(|d| *l^2) + 2*r^2 := by
  have hh : |d|^2 ≤ 2*l^2+2*r^2 := by rw [sq_abs,he]; nlinarith [sq_nonneg (l-r)]
  linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg d),mul_le_mul_of_nonneg_right hd (sq_nonneg r)]

variable {L : Type} [Fintype L] [DecidableEq L]

def errorTerm (h : ℕ) (f : Cube L → ℝ) (i : L) :=
  4^h * (influence 0 f i * √(influence 0 f i)) + influence (h+1) f i

theorem diff_l3 {f : Cube L → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    {S : Finset L} {i : L} (hi : i ∉ S) (h : ℕ) :
    (expect fun y => |diff f S i y| ^ 3) ≤ 2*errorTerm h f i := by
  let l := poly (piece f S i (· ≤ h))
  let r := poly (piece f S i (h < ·))
  let d := diff f S i
  have he : (expect fun y => |d y|^3) ≤
      2*(expect fun y => |d y| * (l y)^2) + 2*(expect fun y => (r y)^2) := by
    refine le_trans (expect_mono (fun y =>
      cubic_bound (diff_bound hf hi y) (piece_split f S i h y))) (le_of_eq ?_)
    unfold expect
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold l r d; ring
  have hd : (expect fun y => |d y|^2) ≤ (√(influence 0 f i))^2 := by
    simp only [sq_abs,Real.sq_sqrt (influence_nonneg _ _ _)]
    exact diff_l2 f S i
  have hl := expect_cauchy (fun y => |d y|) (fun y => (l y)^2) (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity : 0 ≤ (4:ℝ)^h) (influence_nonneg 0 f i))
    hd (by simpa only [←pow_mul,l] using piece_l4 f S i h)
  have hr : (expect fun y => r y ^ 2) ≤ influence (h+1) f i :=
    piece_l2 f S i _ (h+1) (fun _ x => x)
  change (expect fun y => |d y| ^ 3) ≤ _
  unfold errorTerm
  linarith

end
end SAP.Lower.Cube
