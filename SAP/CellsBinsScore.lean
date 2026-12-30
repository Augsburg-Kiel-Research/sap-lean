/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsSelection

@[expose] public section

/-! Converting the colored comparison into both bounds on the side deficit. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

open Cutoff Tiny.Layer
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool)
    (w : ι → ℝ) (c : Choice)

def H := (P.H \ zeroMarks P) \ dropH P y D w c
def S := (P.S \ prelim P y D) \ dropS P y D a c

def score := wt P (H P y D w c) + wt P P.M/2 + wt P P.I +
  (1-6*err)*wt P (S P y D a c) + wt P (chosen P y D a c)

theorem subH : (graph P y D fineδ).H ⊆ H P y D w c := by
  intro i hi
  refine mem_sdiff.mpr ⟨?_,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hi⟩
  rw [← (covers P y D fineδ).all]
  exact (mem_sdiff.mp ((graph P y D fineδ).left_end hi).1).1

theorem score_bound (hp : 0 < P.X.value P.s) :
    (P.mass hp).B + gain P y D a w c - full P - wt P (prelim P y D) -
      6*err*(P.mass hp).S ≤ score P y D a w c := by
  have ht := Price.mono P hp
    (show P.H \ zeroMarks P ⊆ H P y D w c ∪ dropH P y D w c from by
      intro i hi
      by_cases h : i ∈ dropH P y D w c
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  have hd : Disjoint (H P y D w c) (dropH P y D w c) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  rw [Price.union P hd] at ht
  have hs : dropS P y D a c ⊆ P.S \ prelim P y D := (filter_subset _ _).trans (filter_subset _ _)
  have he : wt P (S P y D a c) + wt P (dropS P y D a c) =
      wt P (P.S \ prelim P y D) := Price.diff P hs
  have hh : wt P (P.H \ zeroMarks P) + full P = wt P P.H :=
    Price.diff P (filter_subset _ _)
  have hs' : wt P (P.S \ prelim P y D) + wt P (prelim P y D) = wt P P.S :=
    Price.diff P (filter_subset _ _)
  have hlu : wt P (S P y D a c) ≤ wt P P.S :=
    Price.mono P hp (sdiff_subset.trans sdiff_subset)
  change wt P P.H + wt P P.M/2 + wt P P.I + wt P P.S + _ - _ - _ - 6*err*wt P P.S ≤ _
  unfold score gain
  linarith only [ht,hh,he,hs',mul_le_mul_of_nonneg_left hlu (by rw [err_eq]; norm_num : 0 ≤ err)]

variable {P y D a w}

theorem saturation (hp : 0 < P.X.value P.s) (hn : (P.mass hp).Near)
    (hh : 1/2^32 < (P.mass hp).H) (hf : full P ≤ 3*b)
    (hs : (P.mass hp).S ≤ (P.mass hp).H + 100*b)
    (low : ∀ c, score P y D a w c ≤ 2+2*b) :
    wt P (J P y D a) - wt P (T P y D a) ≤
      saturationCost (P.mass hp).H (wt P (prelim P y D)) (wt P (remain P y D)) := by
  have hj : wt P (J P y D a) ≤ (P.mass hp).J := Price.mono P hp
    ((filter_subset _ _).trans ((graph P y D fineδ).subJ _ (covers P y D fineδ)))
  obtain ⟨c,hc⟩ := cost P y D a w hp
  have h := (score_bound P y D a w c hp).trans (low c)
  have hb : 0 ≤ b := by norm_num [b]
  have h' : (P.mass hp).S ≤ 2*(P.mass hp).H := by
    norm_num [b] at hs hh
    linarith only [hs,hh]
  have hj' : wt P (J P y D a) ≤ 2*(P.mass hp).H := by
    have := hn.J_bounds.2
    norm_num [b] at this hh
    linarith only [this,hj,hh]
  norm_num [saturationCost,err,p] at hc h ⊢
  linarith only [hc,h,hf,h',hj',hb,hn.b_low]

theorem side (hp : 0 < P.X.value P.s) (hn : (P.mass hp).Near)
    (hh : 1/2^32 < (P.mass hp).H) (hf : full P ≤ 3*b)
    (hs : (P.mass hp).S ≤ (P.mass hp).H + 100*b)
    (ho : wt P (prelim P y D) ≤ 1/2^120)
    (hm : wt P (remain P y D) ≤ 1/2^74)
    (low : ∀ c, score P y D a w c ≤ 2+2*b) :
    wt P (J P y D a) - wt P (T P y D a) < sideError (P.mass hp).H :=
  (saturation hp hn hh hf hs low).trans_lt (saturation_cost_bound hh ho hm)

end
end SAP.Quantitative.Saturation
