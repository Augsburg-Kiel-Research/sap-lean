/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerInfluence

@[expose] public section

/-! # From four-query comparison to the full distributional No promise

The supporting line can be used at each left vertex. This avoids applying
the positive part or a nonlinear error term separately to the vertices.
-/

namespace SAP.Lower
open Finset
noncomputable section

/-- Conditional row means, all-open probabilities and influence data for
one answer. The comparison estimate is stated per left vertex. -/
structure Comparison {E U V L : Type} [Fintype E] [Fintype U] [Fintype L]
    [DecidableEq U] (G : Game E U V L) (w : E → ℝ)
    (Q : ℝ → ℝ) (K H C η : ℝ) (h : ℕ) (μ R : ℝ) where
  mean : U → ℝ
  rejection : U → ℝ
  I : U → L → ℝ
  J : V → L → ℝ
  tail : U → ℝ
  mean_eq : ∑ u, G.mass w u * mean u = μ
  rejection_eq : ∑ u, G.mass w u * rejection u = R
  bounds : ∀ u, 0 ≤ mean u ∧ mean u ≤ 1
  nonneg_left : ∀ u i, 0 ≤ I u i
  nonneg_right : ∀ v j, 0 ≤ J v j
  total : ∀ v, ∑ j, J v j ≤ K
  conv : ∀ u i, G.mass w u * I u i ≤
      ∑ e with G.left e = u, w e * J (G.right e) (G.perm e i)
  tail_le : ∀ u, tail u ≤ H
  compare : ∀ u, Q (mean u) - 8*η -
      C * (4^h * (∑ i, I u i * √(I u i)) + tail u) ≤ rejection u

variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq V] [DecidableEq L] [Nonempty L]
    {G : Game E U V L} {w : E → ℝ} {β K H C η d : ℝ} {h : ℕ} {Q : ℝ → ℝ}

theorem Comparison.lower {μ R : ℝ} (A : Comparison G w Q K H C η h μ R)
    (hw : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hno : ∀ a c, G.value w a c ≤ β)
    (ht : ∀ s, 0 ≤ s → s ≤ 1 → Q t + 4*(1-d)*(s-t) ≤ Q s) :
    Q t + 4*(1-d)*(μ-t) - 8*η - C*(4^h * (K * √(β*K)) + H) ≤ R := by
  let z := Q t - 4*(1-d)*t - 8*η - C*H
  let M := fun u => ∑ i, A.I u i * √(A.I u i)
  have he : ∀ u, G.mass w u*z + 4*(1-d)*(G.mass w u*A.mean u) -
      (C*4^h)*(G.mass w u*M u) ≤ G.mass w u * A.rejection u := by
    intro u
    calc
      _ = G.mass w u * (Q t + 4*(1-d)*(A.mean u-t) - 8*η - C*(4^h * M u+H)) := by
        unfold z; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun e _ => hw e)
        unfold M
        linarith [A.compare u,ht _ (A.bounds u).1 (A.bounds u).2,
          mul_le_mul_of_nonneg_left (A.tail_le u) hC]
  have ha := sum_le_sum (s := univ) (fun u _ => he u)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,G.mass_sum,h1,
    A.mean_eq,A.rejection_eq] at ha
  have hb : (∑ u, G.mass w u * M u) ≤ K * √(β*K) :=
    G.decode w hw h1 hK hno A.I A.J A.nonneg_left A.nonneg_right A.total A.conv
  unfold z at ha
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ C*(4:ℝ)^h by positivity)]

theorem Tests.fullNo_of_queries {n m : ℕ} (T : Tests n m) (hn : 0 < n)
    {ξ : ℚ} (hw : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hno : ∀ a c, G.value w a c ≤ β)
    (hq : (q₀ : ℝ) ≤ Q t) (hd : 0 ≤ d) (hu : d ≤ slope)
    (ht : ∀ s, 0 ≤ s → s ≤ 1 → Q t + 4*(1-d)*(s-t) ≤ Q s)
    (hx : 8*η + C*(4^h * (K*√(β*K)) + H) ≤ 4*ξ)
    (A : ∀ a, Comparison G w Q K H C η h (T.μ a) (T.R a)) : T.FullNo ξ := by
  apply T.fullNo_of_affine hd hu
  intro a
  rw [T.open_eqn hn]
  unfold f
  push_cast
  linarith [(A a).lower hw h1 hK hC hno ht]

end
end SAP.Lower
