/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceAlgorithm

@[expose] public section

/-! The two price inequalities and their endpoint bounds at the
precisions used by the saturation and joint comparisons. -/
namespace SAP.Quantitative.Price
open Finset
open Cutoff (classes full short shortNames Retained)
open Position (awayNames)

variable {ι : Type} [DecidableEq ι] (P : Classes ι) (y : ι → ℝ) (D : ι → Bool)
    (hp : 0 < P.X.value P.s) (δ d : ℝ)

def Endpoints :=
  ∃ t : Flow (P.mass hp) (full P) d,
    t.missH = wt P (P.H \ (graph P y D δ).H) ∧ t.missJ = wt P (P.J \ (graph P y D δ).J)

noncomputable def fee := short P + wt P (awayNames P y D)

theorem fee_bound : wt P (exceptional P y D) ≤ fee P y D := by
  have hw := weight_union P (shortNames P) (awayNames P y D)
  have he := Rat.cast_le (K := ℝ) |>.mpr hw
  rw [Rat.cast_add] at he
  unfold fee short wt Cutoff.share exceptional
  rw [← add_div,← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
    (Rat.cast_nonneg.mpr (P.X.value_nonneg _))

variable [Fintype ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (s : Finset ι) (h : Retained X k s) {y : ι → ℝ} {D : ι → Bool}
    (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
    (hp : 0 < X.value s) (hnear : ((classes X k s).mass hp).Near)
    (hf : full (classes X k s) ≤ 3*b)

include h hy hd hnear hf in
theorem reach (V : Plan)
    (low : ∀ z, Covers X s (outputs X k ids hn all V) z → z ≤ 2+b) :
    let Q := classes X k s
    Endpoints Q y D hp V.δ (deficiency V.N V.L (fee Q y D)) := by
  let Q := classes X k s
  have ha := prices Q V y D hp hnear (fee_bound Q y D)
    (fun _ _ hu r hr => low _ (offer_score X k ids hn all V r s h hy hd hu hp hr))
  exact Network.accounting hp (covers Q y D V.δ) ha hnear hf

include h hy hd hnear hf in
theorem reach_fine
    (low : ∀ z, Covers X s (outputs X k ids hn all Plan.narrow) z → z ≤ 2+b) :
    let Q := classes X k s
    Endpoints Q y D hp fineδ (fine (fee Q y D)) := by
  have he := reach X k ids hn all s h hy hd hp hnear hf Plan.narrow low
  simpa only [Plan.narrow,fineδ,fine,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] using he

include h hy hd hnear hf in
theorem reach_coarse
    (low : ∀ z, Covers X s (outputs X k ids hn all Plan.wide) z → z ≤ 2+b) :
    let Q := classes X k s
    Endpoints Q y D hp coarseδ (coarse (fee Q y D)) := by
  have he := reach X k ids hn all s h hy hd hp hnear hf Plan.wide low
  simpa only [Plan.wide,coarseδ,coarse,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] using he

end SAP.Quantitative.Price
