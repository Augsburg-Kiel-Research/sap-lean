/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.UnifiedScores
public import SAPKB.JointScore
public import SAPKB.MixedProfit
public import SAPKB.OuterScore

@[expose] public section


/-! Each remaining comparison may assume all these inequalities.
The algorithm only computes the trial lists and compares their values. -/
namespace SAP.Quantitative.Cutoff
open Price

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (tag : ι ↪ Fin (Fintype.card ι))
    {s : Finset ι} {y : ι → ℝ} {D : ι → Bool} (hy : X.Fits s y)
    (hs : Retained X k s) (hp : 0 < X.value s)
    (hd : Position.Sides (classes X k s) y D)

structure Prepared (P : Classes ι) (y : ι → ℝ) (D : ι → Bool)
    (hp : 0 < P.X.value P.s) : Prop where
  near : (P.mass hp).Near
  tall : 1/2^32 < (P.mass hp).H
  small : (P.mass hp).S ≤ (P.mass hp).H + 100*b
  full_bound : full P ≤ 3*b
  preliminary : wt P (Saturation.prelim P y D) ≤ 1/2^120
  losses : Losses P y D

include hy hs hd in
theorem prepare (low : Quiet X s (comparisons X k ids hn all tag cutWidth (Contact.depth n))) :
    Prepared (classes X k s) y D hp := by
  let P := classes X k s
  unfold comparisons at low
  have he := low.left.left.left.left.left
  have hi := early_high X k ids hn all tag _ _ he
  have h := initial_near X k ids hn all tag hy hs hp he
  have ht : 1/2^32 < (P.mass hp).H := by
    by_contra! hh
    obtain ⟨_,hc,hz⟩ := low_complete X k ids hn all s hs ⟨y,hy⟩ hp h hh
    exact hz.not_ge (low.left.left.left.left.right _ hc)
  have hm := (mixed_upper X k ids hn all tag hy hd hs hp he).2
  have hf := (high_bounds X k ids hn all s hs hy hd hp h hi).1
  have ho := outer_bound X k ids tag all hy hd hn hs hp h hi low.left.left.left.right
  have hj := low.left.left.right _ (joint_score X k ids tag all hy hd hp)
  exact ⟨h,ht,hm,hf,ho.2,loss_scores X k ids hn all hy hs hp hd h hi low.left.right low.right hj⟩

end SAP.Quantitative.Cutoff
