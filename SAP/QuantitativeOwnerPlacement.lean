/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerLayout

@[expose] public section

/-!
The displaced explicit floor tasks fit at every paired and unpaired overlap. Both edges give enough room to support the scale sweep.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}

def main (A : ι) := if Q.major A then Q.r A - U.rise A else U.d * Q.r A
def edge (Q : Data ι) (j : ι) := (1+1/2^38)*Q.h j

def scene : Saturation.Scene ι where
  a := Q.a
  H := Q.H
  F := U.G
  main := U.main
  band := Q.r
  bottom := U.fall
  edge := edge Q
  v := Q.v U.G
  u := Q.u
  κ := κ
  query := false

theorem floor_sub : U.G ⊆ Q.floor := U.sub.trans (Q.sub c)
theorem pos : 0 < U.d := lt_of_lt_of_le (by norm_num) U.scale.1
theorem main_major (h : Q.major A) : U.main A = Q.r A - U.rise A := ite_eq_left h
theorem main_minor (h : ¬Q.major A) : U.main A = U.d*Q.r A := ite_eq_right h

theorem lid_pos (ha : A ∈ Q.H) : Q.v U.G A / 2^154 ≤ U.rise A := by
  apply le_trans _ (U.roof _ ha).1
  have hp := Data.v_nonneg U.floor_sub ha
  have hd := mul_le_mul_of_nonneg_right U.scale.1 hp
  have hh : (1:ℚ)/2^154 ≤ 1/2^24 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by decide))
  rw [div_eq_inv_mul,← one_div]
  refine (mul_le_mul_of_nonneg_right hh hp).trans (le_min ?_ ?_)
  · linarith only [hp,hd]
  · unfold κ
    linarith only [hp,Q.v_le U.G A]

theorem clearance (ha : A ∈ Q.H) :
    U.d*Q.r A ≤ U.main A ∧ U.main A ≤ Q.r A ∧
    Q.v U.G A/2^154 ≤ Q.r A - U.main A := by
  have hp := (Data.propsH ha).2.2.1
  have hh := U.lid_pos ha
  have hd := mul_le_mul_of_nonneg_right U.scale.2 hp.le
  have he := Data.v_nonneg U.floor_sub ha
  by_cases hm : Q.major A
  · rw [U.main_major hm,sub_sub_cancel]
    have hcap := (U.roof A ha).2.2
    unfold κ at hcap
    exact ⟨by linarith only [hcap,hp,hd],
      sub_le_self _ ((div_nonneg he (by positivity)).trans hh),hh⟩
  rw [U.main_minor hm]
  have hv := Q.v_le U.G A
  have hg : Q.v U.G A/2^154 ≤ Q.v U.G A/2 := div_le_div_of_nonneg_left he
    (by norm_num) (le_self_pow₀ (by norm_num) (by decide))
  exact ⟨le_rfl,by linarith only [hp,hd],by linarith only [hg,hp,hd,hv]⟩

theorem fall_low (hj : j ∈ U.G) : 8/100*Q.u j ≤ U.fall j :=
  (mul_le_mul_of_nonneg_right U.scale.1
    (Data.ranges (Data.propsF (U.floor_sub hj)).1).2.2.1).trans (U.floor j hj).1

theorem fall_top (hj : j ∈ U.G) : U.fall j + Q.h j ≤ edge Q j := by
  have hh := (Data.ranges (Data.propsF (U.floor_sub hj)).1).2.2.2
  unfold edge
  linarith only [hh,(U.floor j hj).2]

theorem unpaired (hj : j ∈ U.G) (ha : A ∈ Q.H) (hm : Q.X.Meet j A) (hn : ¬Q.Pair A j) :
    edge Q j ≤ U.main A := by
  have hr := (Data.propsH ha).2.2.1
  have ht := U.floor_sub hj
  unfold edge
  by_cases hh : Q.major A
  · rw [U.main_major hh]
    have hs : Q.h j < (1-κ)*Q.r A := lt_of_not_ge (fun he => hn ⟨hm,he⟩)
    have hcap := (U.roof A ha).2.2
    unfold κ at hs hcap
    linarith only [hs,hcap,hr]
  have hu := Data.access (Data.propsJ (Data.propsF ht).1).2.1 ha hm
  rw [(Data.propsF ht).2] at hu
  have hg := (Data.minor ha hh).trans_le (mul_le_mul_of_nonneg_right fraction_le
    (Rat.cast_nonneg.mpr hr.le))
  have hl : (Q.h j:ℝ) ≤ 1/2^49*(Q.r A:ℝ) :=
    ((le_add_of_nonneg_left (Data.ranges (Data.propsF ht).1).1).trans hu).trans hg.le
  have hq : Q.h j ≤ 1/2^49*Q.r A := Rat.cast_le (K := ℝ) |>.mp (by push_cast; exact hl)
  exact le_trans (by linarith only [hq,hr,mul_le_mul_of_nonneg_right U.scale.1 hr.le])
    (U.clearance ha).1

end Layout
end
end SAP.Quantitative.Owner
