/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGRange

@[expose] public section

/-! # The tails pin down both boundary constants -/

namespace SAP.Lower.Gaussian
open Primitive Set Filter Topology
noncomputable section

variable {n : ℕ} {S : Axes} {r : ℝ}

theorem integral_bounds {f : ℝ → ℝ} (hf : Continuous f) {m M : ℝ} (hr : 0 ≤ r)
    (hl : ∀ t ∈ Icc 0 r, m ≤ f t) (hu : ∀ t ∈ Icc 0 r, f t ≤ M) :
    m*r ≤ integral f r ∧ integral f r ≤ M*r := by
  rw [←sub_zero (integral f r),←zero hf,difference hf hr]
  constructor
  · simpa only [area,sub_zero] using le_csSup (bounded hf hr) (lower_mem m hl)
  · simpa only [area,sub_zero] using csSup_le (nonempty hf _ _) (fun _ hz => upper hr M hu hz)

theorem line_lower (hb : Bounded n) (hs : S.card = n+2) (hr : Safe (n+2) r) (a : ℝ) :
    Φ a ^ (n+2) - decay n a*r ≤ C (n+2) S (line a) r := by
  rw [C,product_line,hs]
  exact sub_le_sub_left (integral_bounds (flux_cont_at n _ _) hr.1
    (fun t ht => flux_nonneg hb hs (hr.down ht) _) (fun t ht => flux_le hb hs (hr.down ht) a)).2 _

theorem upper_of (hb : Bounded n) (hs : S.card = n+2) (hr : Safe (n+2) r) (x : Quad) :
    C (n+2) S x r ≤ product S x := by
  rw [C]
  apply sub_le_self
  rcases hr.1.eq_or_lt with h|h
  · rw [←h,zero (flux_cont_at _ _ _)]
  obtain ⟨t,ht,he⟩ := slope_value _ _ h (fun t _ => derivative (flux_cont_at n S x) t)
  rw [slope_def_field,zero (flux_cont_at _ _ _),sub_zero,sub_zero] at he
  rw [(div_eq_iff h.ne').mp he]
  exact mul_nonneg (flux_nonneg hb hs (hr.down ht) x) h.le

theorem phi_limit : Tendsto φ atTop (𝓝 0) := by
  have he : Tendsto bell atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num : (0:ℝ) < 2)))
  simpa only [φ,zero_div] using! he.div_const (√(2*pi))

theorem decay_limit (n : ℕ) : Tendsto (decay n) atTop (𝓝 0) := by
  simpa [decay] using! (((phi_limit.const_mul 4).mul_const (φ 0)).const_mul
    (((n:ℝ)+2)*(n+1))).div_const 2

theorem lower_of (hb : Bounded n) (hc : Bounded (n+1)) (hs : S.card = n+2)
    (hr : Safe (n+2) r) (x : Quad) : 0 ≤ C (n+2) S x r := by
  have hl : Tendsto (fun a => -(decay n a*r)) atTop (𝓝 0) := by
    simpa using ((decay_limit n).mul_const r).neg
  apply le_of_tendsto hl
  have he : ∀ᶠ a : ℝ in atTop, ∀ i, -a ≤ x i :=
    eventually_all.mpr fun i => (eventually_ge_atTop (-x i)).mono (fun a ha => by linarith)
  filter_upwards [he] with a ha
  have hd : decay n (-a) = decay n a := by simp [decay,φ,bell]
  have h := line_lower hb hs hr (-a)
  rw [hd] at h
  exact le_trans (by linarith [pow_nonneg (cdf_bounds (-a)).1.le (n+2)]) (h.trans
    (monotone_of hc hs hr (show line (-a) ≤ x from ha)))

theorem bounded (n : ℕ) : Bounded n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hs r hr x
    match n with
    | 0 | 1 => exact ⟨(product_range S x).1,le_rfl⟩
    | n+2 => exact ⟨lower_of (ih n (by omega)) (ih (n+1) (by omega)) hs hr x,
        upper_of (ih n (by omega)) hs hr x⟩

theorem C_range (hs : S.card = n) (hr : Safe n r) (x : Quad) :
    0 ≤ C n S x r ∧ C n S x r ≤ 1 :=
  ⟨(bounded n hs hr x).1,(bounded n hs hr x).2.trans (product_range S x).2⟩

theorem top_limit (hs : S.card = n+2) (hr : Safe (n+2) r) :
    Tendsto (fun a => C (n+2) S (line a) r) atTop (𝓝 1) := by
  have hl : Tendsto (fun a => Φ a ^ (n+2) - decay n a*r) atTop (𝓝 1) := by
    simpa using (cdf_limit.pow (n+2)).sub ((decay_limit n).mul_const r)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (line_lower (bounded n) hs hr) (fun _ => (C_range hs hr _).2)

end
end SAP.Lower.Gaussian
