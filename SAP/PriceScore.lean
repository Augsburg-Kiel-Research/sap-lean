/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceBill

@[expose] public section

namespace SAP.Quantitative.Price
open Finset
open Cutoff (e n)
noncomputable section
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (V : Plan) (y : ι → ℝ)
    (D : ι → Bool) (a : Bool) (U : Finset ι) (r : ℕ)

theorem loss_eq (hp : 0 < P.X.value P.s) :
    loss P V y D a U r * P.X.value P.s = 3*(cost P V y D a U r:ℝ) := by
  simp only [loss,cost,wt,Cutoff.share,Rat.cast_add,add_mul,mul_add,
    div_mul_cancel₀ _ (show (P.X.value P.s:ℝ) ≠ 0 from Rat.cast_ne_zero.mpr hp.ne')]

omit [DecidableEq ι] in
theorem A_eq (hp : 0 < P.X.value P.s) :
    (P.mass hp).A * P.X.value P.s = 3*(P.rowA:ℝ) := by
  have he : P.X.value P.I + P.X.value P.J + P.X.value P.S = P.X.value P.small := by
    linarith only [P.near_far,P.split_near]
  have h := Rat.cast_inj (α := ℝ) |>.mpr he
  rw [Rat.cast_add,Rat.cast_add] at h
  simp only [Mass.A,Classes.mass,Classes.rowA,add_mul,div_mul_eq_mul_div,
    div_mul_cancel₀ _ (show (P.X.value P.s:ℝ) ≠ 0 from Rat.cast_ne_zero.mpr hp.ne'),
    Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  linarith only [h]

theorem price_score (hp : 0 < P.X.value P.s) (hu : U ⊆ (graph P y D V.δ).left a)
    (xs : List (Answer ι))
    (h : ∀ t ∈ range trials, ∃ z ∈ xs, (1-8*e)*bench P V y D a U r t ≤ P.X.value z.tasks) :
    Covers P.X P.s xs (offer P V y D a U hp r) := by
  obtain ⟨t,ht,he⟩ := thinned P V y a U r
  obtain ⟨z,hz,hb⟩ := h t ht
  obtain ⟨hw,hl⟩ := bill P V y D a U r t hu
  have he' := Rat.cast_le (K := ℝ) |>.mpr he
  rw [trials,Rat.cast_mul,Rat.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] at he'
  have hb' := Rat.cast_le (K := ℝ) |>.mpr hb
  rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Cutoff.cast_e] at hb'
  have hw' := Rat.cast_le (K := ℝ) |>.mpr hw
  simp only [Rat.cast_add] at hw'
  have hl' := Rat.cast_le (K := ℝ) |>.mpr hl
  have ht' : (0:ℝ) < P.X.value P.s := Rat.cast_pos.mpr hp
  have ht'' : (0:ℝ) < f := by norm_num [f]
  refine ⟨z,hz,?_⟩
  rw [offer,sub_mul,sub_mul,sub_mul,add_mul,A_eq P hp,loss_eq P V y D a U r hp,
    wt,Cutoff.share,div_mul_cancel₀ _ ht'.ne']
  have hg : 3*(P.X.value (eliminated P V y a U r t):ℝ) ≤ error*P.X.value P.s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (3:ℝ)/2^210 ≤ error from le_add_of_nonneg_left (by unfold b; positivity)) ht'.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [he']
  linarith only [hw',hb',hg,mul_le_mul_of_nonneg_left hl' ht''.le,mul_pos ht'' ht']

end
end SAP.Quantitative.Price
