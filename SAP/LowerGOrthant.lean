/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGCondition
public import SAP.LowerLeibniz

@[expose] public section

/-! # The finite-dimensional joint distribution by correlation integration -/

namespace SAP.Lower.Gaussian
open Primitive Set
noncomputable section

abbrev Family := Axes → Quad → ℝ → ℝ

def product (S : Axes) (x : Quad) := ∏ i ∈ S, Φ (x i)

def pairs (S : Axes) (f : Idx → Idx → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, f i j

def two (F : Family) (S : Axes) (x : Quad) (r : ℝ) (i j : Idx) :=
  pair i j x r * F ((S.erase i).erase j) (cond₂ i j x r) (step (step r))

def flux (F : Family) (S : Axes) (x : Quad) (r : ℝ) := pairs S (two F S x r)/2

def C : ℕ → Family
  | 0, S, x, _ => product S x
  | 1, S, x, _ => product S x
  | n+2, S, x, r => product S x - integral (flux (C n) S x) r

def grad (n : ℕ) (S : Axes) (x v : Quad) (r : ℝ) :=
  ∑ i ∈ S, v i * φ (x i) * C (n-1) (S.erase i) (cond i x r) (step r)

def flow (n : ℕ) := flux (C (n-2))

def regular (F : Family) := ∀ S, Continuous (fun p : Quad × ℝ => F S p.1 p.2)

theorem product_cont (S : Axes) : Continuous (product S) :=
  continuous_finsetProd S (fun i _ => cdf_cont.comp (continuous_apply i))

theorem two_cont {F : Family} (hf : regular F) (S : Axes) (i j : Idx) :
    Continuous (fun p : Quad × ℝ => two F S p.1 p.2 i j) :=
  (pair_cont i j).mul ((hf _).comp
    ((cond₂_cont i j).prodMk (step_cont.comp (step_cont.comp continuous_snd))))

theorem flux_cont {F : Family} (hf : regular F) : regular (flux F) := by
  intro S
  exact (continuous_finsetSum S fun i _ =>
    continuous_finsetSum (S.erase i) fun j _ => two_cont hf S i j).div_const 2

theorem regular.atPoint {F : Family} (hf : regular F) (S : Axes) (x : Quad) : Continuous (F S x) :=
  (hf S).comp ((continuous_const (y := x)).prodMk (continuous_id (X := ℝ)))

theorem regular.integrated {F : Family} (hf : regular F) (S : Axes) :
    Continuous (fun p : Quad × ℝ => integral (F S p.1) p.2) := by
  exact param (fun p : Quad × ℝ => F S p.1) Prod.snd
    ((hf S).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd

theorem C_cont (n : ℕ) : regular (C n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S
    match n with
    | 0 => exact (product_cont S).comp continuous_fst
    | 1 => exact (product_cont S).comp continuous_fst
    | n+2 =>
      change Continuous (fun p : Quad × ℝ => product S p.1 - integral (flux (C n) S p.1) p.2)
      exact ((product_cont S).comp continuous_fst).sub
        ((flux_cont (ih n (by omega))).integrated S)

theorem flow_cont (n : ℕ) : regular (flow n) := flux_cont (C_cont _)

theorem flux_cont_at (n : ℕ) (S : Axes) (x : Quad) : Continuous (flux (C n) S x) :=
  (flux_cont (C_cont n)).atPoint S x

theorem flow_cont_at (n : ℕ) (S : Axes) (x : Quad) : Continuous (flow n S x) :=
  flux_cont_at _ _ _

theorem sigma_zero : sigma 0 = 1 := by norm_num [sigma]
theorem step_zero : step 0 = 0 := by simp [step]
theorem cond_zero (x : Quad) (i : Idx) : cond i x 0 = x := by
  funext j
  simp [cond,sigma_zero]

theorem C_zero (n : ℕ) (S : Axes) (x : Quad) : C n S x 0 = product S x := by
  match n with
  | 0 | 1 => rfl
  | n+2 => rw [C,zero (flux_cont_at n S x),sub_zero]

theorem grad_zero (n : ℕ) (S : Axes) (x v : Quad) : grad n S x v 0 =
    ∑ i ∈ S, v i * φ (x i) * product (S.erase i) x := by
  simp only [grad,cond_zero,step_zero,C_zero]

theorem flow_trivial {S : Axes} (h : S.card ≤ 1) (n : ℕ) (x : Quad) (r : ℝ) :
    flow n S x r = 0 := by
  unfold flow flux pairs
  suffices (∑ i ∈ S, ∑ j ∈ S.erase i, two (C (n-2)) S x r i j) = 0 by rw [this,zero_div]
  refine Finset.sum_eq_zero fun i hi => ?_
  have he : S.erase i = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi];omega)
  rw [he,Finset.sum_empty]

theorem erase_swap (S : Axes) (i j : Idx) : (S.erase i).erase j = (S.erase j).erase i := by
  ext k
  simp only [Finset.mem_erase]
  tauto

theorem two_swap (F : Family) (S : Axes) (x : Quad) {r : ℝ} (h : Safe 2 r) (i j : Idx) :
    two F S x r i j = two F S x r j i := by
  rw [two,two,pair_swap i j x h,cond₂_swap i j x h,erase_swap S i j]

theorem pairs_swap (S : Axes) (f : Idx → Idx → ℝ) :
    pairs S f = pairs S (fun i j => f j i) := by
  unfold pairs
  have he : ∀ g : Idx → Idx → ℝ, (∑ i ∈ S, ∑ j ∈ S.erase i, g i j) =
      (∑ i ∈ S, ∑ j ∈ S, g i j) - ∑ i ∈ S, g i i := by
    intro g
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_erase_eq_sub hi
  rw [he f,he (fun i j => f j i),Finset.sum_comm]

end
end SAP.Lower.Gaussian
