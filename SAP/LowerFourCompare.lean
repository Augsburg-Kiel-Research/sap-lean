/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerConvex

@[expose] public section

/-! # Isolating the analytic four-query estimate

The same comparison applies to all alphabet sizes, answers and graphs.
The influence data supplied to the decoding argument are the actual biased
Fourier coefficients of the row functions.
-/

namespace SAP.Lower
open Finset Cube
noncomputable section

def FourCompare (Q : ℝ → ℝ) (C η : ℝ) : Prop :=
  ∀ {L : Type} [Fintype L] [DecidableEq L] (h : ℕ), 0 < h →
    ∀ g : Cube L → ℝ, (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
    Q (mean g) - 8*η - C *
      (4^h * (∑ i, influence 0 g i * √(influence 0 g i)) + ∑ i, influence (h+1) g i)
      ≤ reject g

namespace Game
variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq L] (G : Game E U V L) (Δ s : ℕ)

def comparison (hs : 0 < s) {Q : ℝ → ℝ} {K H C η : ℝ} {h : ℕ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hh : 0 < h) (hk : Decay s 0 K) (ht : Decay s (h+1) H)
    (hc : FourCompare Q C η) (a : Finset ℕ) :
    Comparison G (G.weight Δ) Q K H C η h ((G.list Δ s).μ a) ((G.list Δ s).R a) where
  mean u := Cube.mean (G.fLeft s a u)
  rejection u := Cube.reject (G.fLeft s a u)
  I u := influence 0 (G.fLeft s a u)
  J v := influence 0 (fRight s a v)
  tail u := ∑ i, influence (h+1) (G.fLeft s a u) i
  mean_eq := G.mean_eq Δ s a
  rejection_eq := G.rejection Δ s a
  bounds u := avg.unit fun z => avg.unit fun j => G.fLeft_bounds s a u (input z j)
  nonneg_left _ _ := influence_nonneg _ _ _
  nonneg_right _ _ := influence_nonneg _ _ _
  total := total_right s hs hK hk a
  conv u i := G.convex_mass Δ s a u 0 i
  tail_le := G.total_left s hs hH ht a
  compare u := hc h hh (G.fLeft s a u) (G.fLeft_bounds s a u)

end Game
end
end SAP.Lower
