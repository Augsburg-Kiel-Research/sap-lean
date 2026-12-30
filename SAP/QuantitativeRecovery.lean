/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Quantitative

@[expose] public section

/-!
# The two final profit comparisons

All inputs are profits, including expectations of profits. The inequalities
below only use the first moments of the random choices made in the analysis.
They do not require independent profit variables.
-/
noncomputable section
namespace SAP.Quantitative

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def delta (H : ℝ) : ℝ := (1 / 2^37) * H

def p : ℝ := 1 / 2^19

def tau : ℝ := (49/100) * (34/10000) / 7

def binLoss : ℝ := 24*p/12

def sweepLoss (H : ℝ) : ℝ := 2*H*(1/2^112)

/-- The floor event requires one marked owner. The ceiling event also
requires an unmarked owner and a successful fair coin. -/
def recoveryRate : ℝ :=
  (795/1000)*(2/100) + (66/100)*(1/2)*(2/100)*(98/100)

theorem recoveryRate_gt : 2235/100000 < recoveryRate := by norm_num [recoveryRate]

/-- Sufficient inequalities for the local reservation budgets. The log
factor of the ceiling density estimate can be rounded up to 2.4. -/
theorem reservation_budgets :
    12*(34/10000 : ℝ) < 1/24 ∧
    (92/100 : ℝ)*(1+1/12) < 1 ∧
    (795/1000 : ℝ)*25/24 < 99/100*(8395/10000) ∧
    (66/100 : ℝ)/(839/1000) + (66/100)*2*(24/10)/(24*(68/100)) < 99/100 := by
  norm_num

/-- `base` is the surviving second-row score. `F` counts the explicit
tasks, `G` the easy tasks, `D` the obstructed tasks and `W` the uncharged
tasks lost at boundaries. These quantities are expectations. -/
structure Recovery (H x Y base : ℝ) where
  F : ℝ
  G : ℝ
  D : ℝ
  W : ℝ
  explicit : p * (1-6*p) * x ≤ F
  boundary : W ≤ binLoss*p*Y
  obstructed : (1-(binLoss+8*p))*p*Y ≤ D + G

namespace Recovery
variable {H x Y base : ℝ} (t : Recovery H x Y base)

def easy : ℝ := base + t.F - p*Y - t.W + tau*t.G - sweepLoss H

def owner : ℝ := base + (98/100)*t.F - p*Y - t.W + recoveryRate*t.D - sweepLoss H

theorem small_error (hH : 1/2^32 < H) : b + sweepLoss H ≤ (1/100)*delta H := by
  norm_num [b, sweepLoss, delta] at hH ⊢
  linarith only [hH]

theorem easy_bound (hH : 1/2^32 < H) (hx : (49/100)*H ≤ x)
    (hu : Y ≤ x + delta H) (hb : 2 - delta H ≤ base)
    (he : t.easy ≤ 2+b) : t.G < (98/1000)*p*x := by
  have he' : tau*t.G ≤ (101/100)*delta H + p*(Y-x) + 6*p^2*x + binLoss*p*Y := by
    unfold easy at he
    linarith only [small_error hH, he, hb, t.explicit, t.boundary]
  norm_num [tau, binLoss, p, delta] at hH hx hu he' ⊢
  linarith only [hH, hx, hu, he']

theorem obstructed_bound (hH : 1/2^32 < H) (hx : (49/100)*H ≤ x)
    (hl : x - delta H ≤ Y) (hg : t.G < (98/1000)*p*x) :
    (901/1000)*p*x < t.D := by
  have ht := t.obstructed
  norm_num [binLoss, p, delta] at hH hx hl hg ht ⊢
  linarith only [hH, hx, hl, hg, ht]

theorem owner_gain (hH : 1/2^32 < H) (hx : (49/100)*H ≤ x)
    (hu : Y ≤ x + delta H) (hd : (901/1000)*p*x < t.D) :
    3*delta H < (98/100)*t.F - p*Y + recoveryRate*t.D - t.W := by
  have hf := t.explicit
  have hw := t.boundary
  norm_num [recoveryRate, binLoss, p, delta] at hH hx hu hd hf hw ⊢
  linarith only [hH, hx, hu, hd, hf, hw]

/-- One of the two trials exceeds the allowed surplus. Neither a limiting
argument nor a strict positive lower bound depending on the instance is needed. -/
theorem gain (hH : 1/2^32 < H) (hx : (49/100)*H ≤ x)
    (hl : x - delta H ≤ Y) (hu : Y ≤ x + delta H) (hb : 2 - delta H ≤ base) :
    2+b < t.easy ∨ 2+b < t.owner := by
  by_cases he : t.easy ≤ 2+b
  · have hg := t.easy_bound hH hx hu hb he
    have hd := t.obstructed_bound hH hx hl hg
    have hgain := t.owner_gain hH hx hu hd
    have heps := small_error hH
    have hpos : 0 < delta H := mul_pos (by norm_num) ((by norm_num : (0:ℝ) < 1/2^32).trans hH)
    right
    unfold owner
    linarith only [hgain, heps, hb, hpos]
  · exact Or.inl (lt_of_not_ge he)

end Recovery
end SAP.Quantitative
