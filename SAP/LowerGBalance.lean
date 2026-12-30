/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGTriple

@[expose] public section

/-! # Cancellation of the pair and triple terms in the mixed derivatives -/

namespace SAP.Lower.Gaussian
noncomputable section

def W (n : ℕ) (S : Axes) (x v : Quad) (r : ℝ) (i j : Idx) :=
  v i*(x i+r*x j)/sigma r ^ 2 * two (C n) S x r i j

def radialPair (n : ℕ) (S : Axes) (x v : Quad) (r : ℝ) (i j : Idx) :=
  W n S x v r i j - (1+2*step r)/2 *
    ∑ k ∈ (S.erase i).erase j, v i * tri n S x r i j k

def cartesianPair (n : ℕ) (S : Axes) (x v : Quad) (r : ℝ) (i j : Idx) :=
  -(W n S x v r i j + W n S x v r j i) +
    ∑ k ∈ (S.erase i).erase j, (v k + step r*(v i+v j)) * tri n S x r i j k

def mixed (n : ℕ) (S : Axes) (x v : Quad) (r : ℝ) := pairs S (radialPair n S x v r)

theorem compose_path {f : Quad → ℝ → ℝ} (hf : Continuous (fun p : Quad × ℝ => f p.1 p.2))
    {x : ℝ → Quad} (hx : Continuous x) :
    Continuous (fun p : ℝ × ℝ => f (x p.1) p.2) :=
  hf.comp ((hx.comp continuous_fst).prodMk continuous_snd)

theorem mixed_cont (n : ℕ) (S : Axes) (x v : ℝ → Quad) (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ => mixed n S (x p.1) (v p.1) p.2) := by
  have hc' (i : Idx) : Continuous (fun p : ℝ × ℝ => x p.1 i) :=
    ((continuous_apply i).comp hx).comp continuous_fst
  have hv' (i : Idx) : Continuous (fun p : ℝ × ℝ => v p.1 i) :=
    ((continuous_apply i).comp hv).comp continuous_fst
  refine continuous_finsetSum S fun i _ => continuous_finsetSum (S.erase i) fun j _ => ?_
  have hw : Continuous (fun p : ℝ × ℝ => W n S (x p.1) (v p.1) p.2 i j) :=
    (((hv' i).mul ((hc' i).add (continuous_snd.mul (hc' j)))).div
      ((sigma_cont.comp continuous_snd).pow 2) (fun p => (pow_pos (sigma_pos p.2) 2).ne')).mul
      (compose_path (f := fun z r => two (C n) S z r i j) (two_cont (C_cont n) S i j) hx)
  exact hw.sub (((continuous_const.add
    (continuous_const.mul (step_cont.comp continuous_snd))).div_const 2).mul
      (continuous_finsetSum ((S.erase i).erase j) fun k _ =>
        (hv' i).mul (compose_path (f := fun z r => tri n S z r i j k) (tri_cont n S i j k) hx)))

theorem balance {n : ℕ} {S : Axes} (hs : S.card = n+2) (x v : Quad) {r : ℝ}
    (hr : Safe (n+2) r) :
    pairs S (cartesianPair n S x v r)/2 = -mixed n S x v r := by
  have h₂ := triples_v₂ n S x v (hr.two (by omega))
  have h₃ := triples_v₃ hs x v hr
  have hw := pairs_swap S (W n S x v r)
  unfold pairs at hw
  unfold triples at h₂ h₃
  unfold mixed pairs radialPair cartesianPair
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,← Finset.mul_sum]
  simp only [←Finset.mul_sum] at h₂ h₃
  dsimp only at hw
  rw [←hw,h₂,h₃]
  ring

end
end SAP.Lower.Gaussian
