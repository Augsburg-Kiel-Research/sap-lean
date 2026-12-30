/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRecovery

@[expose] public section

/-! A fixed absolute cap on the sweep error suffices throughout the high case. -/
namespace SAP.Quantitative.Recovery

variable {H x Y base : ℝ} (t : Recovery H x Y base)

theorem final_contradiction (hH : 1/2^32 < H) (hx : (49/100)*H ≤ x)
    (hl : x - delta H ≤ Y) (hu : Y ≤ x + delta H) (hb : 2 - delta H ≤ base)
    (he : base + t.F - p*Y - t.W + tau*t.G - 1/2^90 ≤ 2+b)
    (ho : base + (98/100)*t.F - p*Y - t.W + recoveryRate*t.D - 1/2^90 ≤ 2+b) :
    False := by
  have heps : b + 1/2^90 ≤ (1/100)*delta H := by
    norm_num [b,delta] at hH ⊢
    linarith only [hH]
  have hg : t.G < (98/1000)*p*x := by
    have he' : tau*t.G ≤ (101/100)*delta H + p*(Y-x) + 6*p^2*x + binLoss*p*Y := by
      linarith only [heps, he, hb, t.explicit, t.boundary]
    norm_num [tau,binLoss,p,delta] at hH hx hu he' ⊢
    linarith only [hH, hx, hu, he']
  have hd := t.obstructed_bound hH hx hl hg
  have hg' := t.owner_gain hH hx hu hd
  have hpos : 0 < delta H := mul_pos (by norm_num) ((by norm_num : (0:ℝ) < 1/2^32).trans hH)
  linarith only [hg',heps,hb,hpos,ho]

end SAP.Quantitative.Recovery
