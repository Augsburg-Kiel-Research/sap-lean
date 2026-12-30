/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGMixed
public import SAP.LowerMoving

@[expose] public section

/-! # The chain rule for a varying threshold vector and correlation -/

namespace SAP.Lower.Gaussian
open Primitive Set Filter Topology
noncomputable section

theorem grad_cont (n : ℕ) (S : Axes) (x v : Quad) : Continuous (grad n S x v) := by
  refine continuous_finsetSum S fun i _ => continuous_const.mul ?_
  have hi : Continuous (cond i x) := (cond_cont i).comp (continuous_const.prodMk continuous_id)
  exact (C_cont (n-1) (S.erase i)).comp (hi.prodMk step_cont)

theorem regular.path {F : Family} (hf : regular F) (S : Axes) {x : ℝ → Quad}
    (hx : Continuous x) : Continuous (fun p : ℝ × ℝ => F S (x p.1) p.2) :=
  (hf S).comp ((hx.comp continuous_fst).prodMk continuous_snd)

theorem rule_trivial {n : ℕ} (hn : n ≤ 1) : Rule n := by
  intro S hs x v s hp u a _ _ _
  have hb : S.card ≤ 1 := hs.trans_le hn
  have he : grad n S (x s) (v s) (u s) = grad n S (x s) (v s) 0 := by
    unfold grad
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : S.erase i = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi];omega)
    simp only [h,Nat.sub_eq_zero_of_le hn,C,product,Finset.prod_empty]
  rw [flow_trivial hb,mul_zero,sub_zero,he]
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl <;> exact product_deriv hp.atPoint _ _

theorem deriv_integral_sub {F D : ℝ → ℝ → ℝ} {P H u : ℝ → ℝ} {s a : ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (hh : Continuous H) (hu : Continuous u) (hd : HasDerivAt u a s) (hr : 0 ≤ u s)
    (hp : HasDerivAt P (H 0) s)
    (he : ∀ᶠ y in 𝓝 s, ∀ t ∈ Icc 0 (u s), HasDerivAt (fun v => F v t) (-D y t) y)
    (hg : ∀ t ∈ Ioo 0 (u s), HasDerivAt H (D s t) t) :
    HasDerivAt (fun t => P t - integral (F t) (u t)) (H (u s)-a*F s (u s)) s := by
  have hm := moving (F := F) hf hu hd
  have hl := fixed (F := F) (D := fun t r => -D t r) hr hf hD.neg he
  have he' : Continuous (fun r => -D s r) :=
    (hD.comp (continuous_const.prodMk continuous_id)).neg
  rw [on_segment he' hr hh.neg (fun t ht => (hg t ht).neg)] at hl
  have h := hp.fun_sub (hm.fun_add hl)
  simp only [sub_add_cancel,Pi.neg_apply] at h
  exact h.congr_deriv (by ring)

theorem rule_succ {n : ℕ} (ih : Rule n) (ih' : Rule (n+1)) : Rule (n+2) := by
  intro S hs x v s hp u a hc hd hr
  refine deriv_integral_sub (F := fun t => flux (C n) S (x t))
    (D := fun t => mixed n S (x t) (v t)) (P := fun t => product S (x t))
    (H := grad (n+2) S (x s) (v s)) (s := s) (a := a) (u := u)
    ((flux_cont (C_cont n)).path S hp.position)
    (mixed_cont n S x v hp.position hp.velocity)
    (grad_cont (n+2) S (x s) (v s)) hc hd hr.1 (product_deriv hp.atPoint _ _) ?_ ?_
  · filter_upwards [hp.near] with t ht
    exact fun r h => derivative_flux ih hs ht (hr.down h)
  · exact fun t ht => derivative_grad ih' hs (x s) (v s)
      (hr.down (Ioo_subset_Icc_self ht)) ht.1

theorem rule (n : ℕ) : Rule n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact fun {S} h => rule_trivial (n := 0) (by decide) h
    | 1 => exact fun {S} h => rule_trivial (n := 1) (by decide) h
    | n+2 => exact fun {S} h => rule_succ (ih n (by omega)) (ih (n+1) (by omega)) h

theorem fixed_rule {n : ℕ} {S : Axes} (hs : S.card = n) {x v : ℝ → Quad} {s : ℝ}
    (hp : Path x v s) {r : ℝ} (hr : Safe n r) :
    HasDerivAt (fun t => C n S (x t) r) (grad n S (x s) (v s) r) s := by
  simpa only [zero_mul,sub_zero] using
    rule n hs hp continuous_const (hasDerivAt_const s r) hr

end
end SAP.Lower.Gaussian
