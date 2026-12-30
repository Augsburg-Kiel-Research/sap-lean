/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerDecode

@[expose] public section

/-! # The three-halves influence bound for the No case -/

namespace SAP.Lower
open Finset
noncomputable section

theorem weighted_cauchy {ι : Type} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (x i * y i))^2 ≤
    (∑ i, w i * x i ^ 2) * (∑ i, w i * y i ^ 2) := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i) * x i) (fun i => √(w i) * y i)
  have he' : ∀ i, √(w i) * x i * (√(w i) * y i) = w i * (x i * y i) := by
    intro i
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (hw i)]
  simpa only [he',mul_pow,Real.sq_sqrt (hw _)] using he

theorem weighted_sqrt {ι : Type} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, w i * √(x i)) ≤ √(∑ i, w i * x i) := by
  have he := weighted_cauchy w (fun _ => 1) (fun i => √(x i)) hw
  simp only [one_mul,one_pow,mul_one,hs,Real.sq_sqrt (hx _)] at he
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt he)

namespace Game
variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq V] [DecidableEq L] [Nonempty L]
    (G : Game E U V L) (w : E → ℝ)

omit [Fintype U] [Fintype V] [DecidableEq V] [DecidableEq L] [Nonempty L] in
theorem total_influence {K : ℝ} (hw : ∀ e, 0 ≤ w e)
    (I : U → L → ℝ) (J : V → L → ℝ) (hs : ∀ v, ∑ j, J v j ≤ K)
    (hi : ∀ u i, G.mass w u * I u i ≤
      ∑ e with G.left e = u, w e * J (G.right e) (G.perm e i)) (u : U) :
    G.mass w u * (∑ i, I u i) ≤ G.mass w u * K := by
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => hi u i)) ?_
  rw [sum_comm]
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum,(G.perm e).sum_comp (J (G.right e))]
  exact mul_le_mul_of_nonneg_left (hs _) (hw e)

theorem decode {β K : ℝ} (hw : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hK : 0 ≤ K)
    (hno : ∀ a c, G.value w a c ≤ β)
    (I : U → L → ℝ) (J : V → L → ℝ) (hp : ∀ u i, 0 ≤ I u i)
    (hj : ∀ v j, 0 ≤ J v j) (hs : ∀ v, ∑ j, J v j ≤ K)
    (hi : ∀ u i, G.mass w u * I u i ≤
      ∑ e with G.left e = u, w e * J (G.right e) (G.perm e i)) :
    (∑ u, G.mass w u * (∑ i, I u i * √(I u i))) ≤ K * √(β*K) := by
  obtain ⟨a,ha,hm⟩ := G.decoded_max w hw hK hno I J hj hs hi
  have hmu : ∀ u, 0 ≤ G.mass w u := fun u => sum_nonneg fun e _ => hw e
  have he := (weighted_sqrt (G.mass w) (fun u => I u (a u)) hmu
    ((G.mass_sum w).trans h1) (fun u => hp u _)).trans (Real.sqrt_le_sqrt hm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hK)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ G.mass w u * ∑ i, I u i * √(I u (a u)) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha u i)) (hp u i)) (hmu u)
    _ = (G.mass w u * ∑ i, I u i) * √(I u (a u)) := by rw [←sum_mul,mul_assoc]
    _ ≤ (G.mass w u * K) * √(I u (a u)) :=
      mul_le_mul_of_nonneg_right (G.total_influence w hw I J hs hi u) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Game
end
end SAP.Lower
