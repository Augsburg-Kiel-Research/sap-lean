/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelLift

@[expose] public section

/-!
# Interval queries on extendible subpaths
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows Time
variable {ι σ W : Type} {D : Survey σ W} {test : Test ι σ} {l u v r : ℚ}
    {a b c d : σ} {x y z : W}

theorem Regular.restrict (h : Regular D test l r a d)
    (hx : D.Path l u a b x) (hz : D.Path v r c d z) (hl : l ≤ u) (hr : v ≤ r) :
    Regular D test u v b c := by
  intro y hy i p q t hu hp hq hv h₁ h₂
  have hw := D.glue hx (D.glue hy hz)
  have he (k : ℚ) (hk : u ≤ k) (hm : k ≤ v) :
      D.passes test a d (D.join x (D.join y z)) i k ↔ D.passes test b c y i k := by
    rw [Survey.passes,D.right hx (D.glue hy hz) hk,D.left hy hz hm,Survey.passes]
  exact (he _ (hu.trans hp) (hq.trans hv)).mp
    (h _ hw i _ _ _ (hl.trans hu) hp hq (hv.trans hr)
      ((he _ hu ((hp.trans hq).trans hv)).mpr h₁) ((he _ (hu.trans (hp.trans hq)) hv).mpr h₂))

namespace Scene
variable [LinearOrder ι] [Fintype ι] {X : Instance ι} {A : Scene ι} {all : Finset ι}

theorem Correct.regular (hc : A.Correct X) :
    Regular (A.D X all) (A.test X all) (-A.margin X all) (A.margin X all)
      (A.start X all) (A.finish X all) := by
  intro w hw i p q z _ hp hq _
  exact Complete.convex hw hc i hp hq

end Scene
end SAP.Quantitative.Trim
