/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Algorithm
public import SAPKB.Prepare

@[expose] public section

/-! The strict approximation at the original capacity. A low score on all
trials implies the two saturation estimates. The heavier side then gives
an instance of the owner comparison, contradicting the low scores. -/
namespace SAP.Quantitative.Cutoff
open Saturation
noncomputable section

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (tag : ι ↪ Fin (Fintype.card ι))


theorem strict_gain (k : ℕ) (s : Finset ι) (y : ι → ℝ)
    (hy : X.Fits s y) (hp : 0 < X.value s) (hs : Retained X k s) :
    ¬Quiet X s (candidates X ids hn all tag cutWidth k) := by
  intro low
  unfold candidates at low
  let P := classes X k s
  obtain ⟨D,hd⟩ := Position.sides (P := P) hy (radius_small X k)
  have h := prepare X k ids hn all tag hy hs hp hd low.left.left
  have he : ∀ t, Covers X s (sweepOutputs X k ids hn all) t → t ≤ 2+2*b :=
    fun t hc => (low.left.right t hc).trans (by norm_num [b])
  have sat (a : Bool) := sweepSide ids hn all hs hy hd hp a he h.near h.tall h.full_bound
    h.small h.preliminary h.losses.tall
  obtain ⟨z,hz⟩ := Owner.Data.ready_side (P := P) hy hd (radius_small X k) hp
    h.near h.tall h.small h.losses (fun a => (sat a).le)
  obtain ⟨t,hc,ht⟩ := owner_complete X k ids hn all s hs hp y D z hy hd h.tall hz
  exact ht.not_ge (low.right t hc)

def solve := algorithm X ids hn all tag cutWidth

theorem solve_approx :
    X.Approx (3/2 - 1/2^128) (solve X ids hn all tag).tasks
      (solve X ids hn all tag).addr :=
  improved (outputs := candidates X ids hn all tag cutWidth)
    (fun k _ => candidates_valid X ids hn all tag cutWidth k)
    (fun k _ => strict_gain X ids hn all tag k)

end
end SAP.Quantitative.Cutoff
