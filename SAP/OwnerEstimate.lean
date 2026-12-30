/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTransport

@[expose] public section


namespace SAP.Quantitative.Owner

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem estimate {q : Mass} {x x' l r Y Z mH mJ mP : ℝ} (h : q.Near)
    (hh : 1/2^32 < q.H) (hs : q.S ≤ q.H + 100*b)
    (reflect : x' ≤ x) (total : l+r ≤ q.S)
    (endpoints : x+x' = q.J-mJ)
    (hH : mH ≤ 1/2^74) (hJ : mJ ≤ 1/2^74) (hP : mP ≤ 1/2^90)
    (left : x-l ≤ sideError q.H) (right : x'-r ≤ sideError q.H)
    (deleted : l+r-(Y+Z) ≤ mP) (floor : Y ≤ l) (ceiling : Z ≤ r) :
    49/100*q.H ≤ x ∧ x-delta q.H ≤ Y ∧ Y ≤ x+delta q.H ∧
      2-delta q.H ≤ q.B - (q.S-(Y+Z)) - mH - 6*b := by
  have hj := h.J_bounds.1
  have hb := h.b_low
  norm_num [delta,sideError,b] at hh hs hH hJ hP left right hj hb ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [reflect,endpoints,hJ,hj,hh]
  · linarith only [hh,left,hP,deleted,ceiling]
  · linarith only [hh,right,hJ,hs,hj,endpoints,total,floor]
  · linarith only [hh,left,right,hH,hJ,hs,hP,hj,hb,endpoints,deleted]

end SAP.Quantitative.Owner
