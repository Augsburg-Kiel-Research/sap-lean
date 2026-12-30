/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Numerical separation in the four-query reduction

All profits before the final scaling are rational. This file treats the two
promise bounds as inputs. Hardness of the promise and existence of a suitable
geometric layout are separate questions.
-/

namespace SAP.Lower

def t : ℚ := 5/7
def p : ℚ := 1-t
def q₀ : ℚ := 19779/100000
def f : ℚ := t-q₀/4
def slope : ℚ := 6273/10000
def u : ℚ := p+3/4-f
def v : ℚ := 1-f
def b : ℚ := 6+slope*p+2*u+2*v

theorem constants :
    f = 1861547/2800000 ∧ u = 1038453/2800000 ∧ v = 938453/2800000 ∧
    b = 5313913/700000 := by
  norm_num [b, u, v, p, f, t, slope, q₀]

theorem limiting_ratio :
    (b+t)/(b+f) = 1107412/1100819 ∧
    1107412/1100819 = (168/167 : ℚ) + 212/183836773 := by
  rw [constants.2.2.2, constants.1]
  norm_num [t]

/-- Open and blocked fractions are taken across all copies before applying the
positive part. A common affine majorant with slope between zero and `slope`
is enough for the promise. -/
theorem tangent {μ W ξ q m : ℚ}
    (hq : q₀ ≤ q) (hm : 0 ≤ m) (hm' : m ≤ slope)
    (h : W ≤ t-q/4 + m*(μ-t) + ξ) :
    W ≤ f + slope*max (μ-t) 0 + ξ := by
  have ha := mul_le_mul_of_nonneg_left (le_max_left (μ-t) 0) hm
  have hb := mul_le_mul_of_nonneg_right hm' (le_max_right (μ-t) 0)
  unfold f
  linarith

def Separates (ρ ξ : ℚ) : Prop :=
  0 < ξ ∧ ξ ≤ 1/1000000 ∧ ρ*(b+f+2*ξ) < b+t-2*ξ

theorem separates_168 : Separates (168/167) (1/1000000) := by
  unfold Separates
  rw [constants.2.2.2, constants.1]
  norm_num [t]

theorem separates_below {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819) :
    ∃ ξ, Separates ρ ξ := by
  have hb : 0 < b+f := by rw [constants.2.2.2, constants.1]; norm_num
  rw [← limiting_ratio.1, lt_div_iff₀ hb] at hr
  have hd : 0 < 4*(1+ρ) := by linarith
  let ξ := min (1/1000000 : ℚ) ((b+t-ρ*(b+f))/(4*(1+ρ)))
  have hl : ξ ≤ (b+t-ρ*(b+f))/(4*(1+ρ)) := min_le_right _ _
  have hx : 0 < ξ := lt_min (by norm_num) (div_pos (sub_pos.mpr hr) hd)
  refine ⟨ξ, hx, min_le_left _ _, ?_⟩
  linarith [(le_div_iff₀ hd).mp hl]

/-- Comparing to this threshold decides the promise on any answer satisfying
the approximation inequalities, even after a common positive scaling. -/
theorem distinguish {ρ ξ n c optimum value : ℚ}
    (hρ : 1 ≤ ρ) (hs : Separates ρ ξ) (hn : 0 < n) (hc : 0 < c)
    (hfeas : value ≤ optimum) (happrox : optimum ≤ ρ*value) :
    ((b+t-2*ξ)*n*c ≤ optimum → (b+f+2*ξ)*n*c < value) ∧
    (optimum ≤ (b+f+2*ξ)*n*c → value ≤ (b+f+2*ξ)*n*c) := by
  refine ⟨?_, fun h => hfeas.trans h⟩
  intro hy
  by_contra! h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ ρ by linarith)
  have he' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs.2.2 hn) hc
  linarith

/-- The accounting loss in the Yes layout is paid by the cubic replication. -/
theorem yes_loss {n₀ ξ : ℚ} (hn : 1 ≤ n₀) (hx : 100 ≤ ξ*n₀) :
    3*(n₀^2+p*n₀-1)+p*n₀ ≤ ξ*(n₀*n₀^2) := by
  have h₁ := mul_le_mul_of_nonneg_right hx (sq_nonneg n₀)
  have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ n₀ by linarith)
  unfold p t
  linarith

/-- A split batch has at most `n₀` cells. Each of at most `2P` intervals
can split a batch at each end. -/
theorem no_loss {n₀ ξ : ℚ} (hx : 100 ≤ ξ*n₀) :
    4*(p*n₀)*n₀ ≤ ξ*(n₀*n₀^2) := by
  have h := mul_le_mul_of_nonneg_right hx (sq_nonneg n₀)
  unfold p t
  linarith [sq_nonneg n₀]

/-- The total profit of the input, prior to scaling. `P` is the number of
selectors of each kind. -/
theorem total_profit {n P D : ℚ} (hPD : P*D = p*n) :
    3*n+3*(n-1)+u*n+(u*n+3)+2*v*n + P*(D-1+slope*D/2) +
      P*(-1+slope*D/2) + 3*n/4 = b*n+p*n-2*P+3*n/4 := by
  unfold b slope
  linarith

theorem missing_anchor {n P value : ℚ} (hP : 0 ≤ P)
    (h : value ≤ b*n+p*n-2*P+3*n/4-u*n) :
    value ≤ (b+f)*n := by
  unfold u at h
  linarith

theorem missing_complement {n g h a z j D value : ℚ}
    (h₀ : g+h ≤ 2*n) (hR : a+z+j*D ≤ 2*n)
    (hvalue : value ≤ g+h+a+z+j*D+slope*p*n+3*(n-1)+2*u*n+3+v*n) :
    value ≤ (b+f)*n := by
  unfold b v
  unfold v at hvalue
  linarith

/-- All selector bonuses are included in the baseline. The loss of one
divider per adjacent pair in a blocked run cancels with the early selectors. -/
theorem yes_transfer {n₀ n D P ξ value reward : ℚ}
    (hn₀ : 1 ≤ n₀) (hx : 100 ≤ ξ*n₀) (hD : D = n₀^2)
    (hP : P = p*n₀) (hn : n = n₀*D)
    (hw : (t-ξ)*n ≤ reward)
    (hvalue : b*n-P*(D-1)-3*(D+P-1)+P*D-2*P+reward ≤ value) :
    (b+t-2*ξ)*n ≤ value := by
  subst n P D
  linarith [yes_loss hn₀ hx]

/-- The bonus on the selectors, whose combined volume is `2*y`, cancels
the slope term from opening the remaining cells. -/
theorem no_transfer {n₀ n P ξ y Z value : ℚ}
    (hx : 100 ≤ ξ*n₀) (hP : P = p*n₀) (hn : n = n₀*n₀^2)
    (hz : Z ≤ n*f+slope*(p*n-y)+n*ξ+4*P*n₀)
    (hv : value ≤ 3*n+Z+slope*y+3*(n-1)+2*u*n+3+2*v*n) :
    value ≤ (b+f+2*ξ)*n := by
  subst P n
  unfold b
  linarith [no_loss hx]

end SAP.Lower
