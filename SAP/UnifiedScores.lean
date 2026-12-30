/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.UnifiedMenu

@[expose] public section


namespace SAP.Quantitative.Cutoff
open Price

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (tag : ι ↪ Fin (Fintype.card ι)) (W m : ℕ)
    {s : Finset ι} {y : ι → ℝ} {D : ι → Bool} (hy : X.Fits s y)
    (hs : Retained X k s) (hp : 0 < X.value s)
    (hd : Position.Sides (classes X k s) y D)

include hy hs hd in
theorem loss_scores (h : ((classes X k s).mass hp).Near)
    (low : Quiet X s (highOutputs X k ids hn all))
    (hf : Quiet X s (Price.outputs X k ids hn all Plan.narrow))
    (hc : Quiet X s (Price.outputs X k ids hn all Plan.wide))
    (hj : let P := classes X k s
          (P.mass hp).C - Joint.miss P y D + Joint.loss P y D Joint.K/2^6 ≤ 2+b) :
    Losses (classes X k s) y D := by
  let P := classes X k s
  obtain ⟨hl,sh,aw,_⟩ := high_bounds X k ids hn all s hs hy hd hp h low
  have he := (high_scores X k ids hn all s hs hy hd hp).1
  have hx : fee P y D ≤ (4+6*4004)*b := by
    change short P + share X s (Position.awayNames P y D) ≤ _
    change short P ≤ 3*b at sh
    linarith only [sh,aw,show 0 ≤ b by norm_num [b]]
  have ha := reach_fine X k ids hn all s hs hy hd hp h hl hf
  have hb := reach_coarse X k ids hn all s hs hy hd hp h hl hc
  exact losses h (low _ he) hx ha hb hj

end SAP.Quantitative.Cutoff
