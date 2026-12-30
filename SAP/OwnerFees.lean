/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceFlows
public import SAP.JointGain

@[expose] public section


namespace SAP.Quantitative.Price
open Finset Cutoff
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool}
    {hp : 0 < P.X.value P.s}

structure Losses (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) : Prop where
  tall : wt P (P.H \ (graph P y D fineδ).H) ≤ 1/2^74
  neighbors : wt P (P.J \ (graph P y D fineδ).J) ≤ 1/2^74
  pairs : Joint.loss P y D Joint.K ≤ 1/2^90

theorem losses (h : (P.mass hp).Near) (hf : (P.mass hp).A + full P ≤ 2+b)
    (hc : fee P y D ≤ (4+6*4004)*b)
    (tf : Endpoints P y D hp fineδ (fine (fee P y D)))
    (tc : Endpoints P y D hp coarseδ (coarse (fee P y D)))
    (hj : (P.mass hp).C - Joint.miss P y D + Joint.loss P y D Joint.K/2^6 ≤ 2+b) :
    Losses P y D := by
  obtain ⟨f,hm,hn⟩ := tf
  obtain ⟨c,_,he⟩ := tc
  have hf' := fine_bound hc
  have hc' := coarse_bound hc
  have a : 4*fine (fee P y D)+12*b ≤ 1/2^74 := by
    norm_num [b] at hf' ⊢
    linarith only [hf']
  have l : Joint.miss P y D ≤ 1/2^97 := by
    unfold Joint.miss
    rw [← he]
    apply (c.missed h hf).2.trans
    norm_num [b] at hc' ⊢
    linarith only [hc']
  obtain ⟨hh,hj'⟩ := f.missed h hf
  rw [hm] at hh
  rw [hn] at hj'
  refine ⟨hh.trans a,hj'.trans a,?_⟩
  have hu : Joint.loss P y D Joint.K ≤ 2^6*(1/2^97+3*b) := by
    linarith only [hj,h.c_low,l]
  exact hu.trans (by norm_num [b])

end SAP.Quantitative.Price
