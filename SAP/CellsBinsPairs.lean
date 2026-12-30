/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsView

@[expose] public section

/-! Pair witnesses and clearances at the extra tall tasks. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def major (A : ι) := A ∈ Q.Hf ∧ fraction * Q.r A ≤ Q.main A
def minor (A : ι) := A ∈ Q.Hf ∧ Q.main A < fraction * Q.r A
def Pair (A j : ι) := Q.X.Meet j A ∧ (1-fineδ)*Q.r A ≤ Q.h j

variable {Q} {A i j k : ι}

theorem minor_bound : fraction ≤ δ := by
  exact one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by decide : 154 ≤ 600))

theorem main_bound (hA : A ∈ Q.H) (hm : Q.major A) : Q.other A ≤ δ*Q.r A := by
  have ha : A ∈ (graph Q.P Q.y Q.D fineδ).left Q.a :=
    mem_filter.mpr ⟨(mem_sdiff.mp hA).1,hm.2⟩
  have ht := (graph Q.P Q.y Q.D fineδ).left_end hm.1
  exact (dominant ht.1 ha).1.le.trans
    (mul_le_mul_of_nonneg_right minor_bound (propsH hA).2.2.1.le)

theorem side_bound (hA : A ∈ Q.H) (hm : Q.minor A) : Q.main A ≤ δ*Q.r A :=
  hm.2.le.trans (mul_le_mul_of_nonneg_right minor_bound (propsH hA).2.2.1.le)

theorem labels (Q : View ι) (A : ι) : Q.major A ∨ Q.minor A ∨ A ∉ Q.Hf := by
  by_cases h : A ∈ Q.Hf
  · rcases le_or_gt (fraction * Q.r A) (Q.main A) with he|he
    · exact .inl ⟨h,he⟩
    · exact .inr (.inl ⟨h,he⟩)
  exact .inr (.inr h)

theorem normal_spec (hA : A ∈ Q.H) : Clamped (Q.r A) (Q.main A) (Q.normal A) :=
  rounded_spec Q.hy (propsH hA).1

theorem normal_upper (hA : A ∈ Q.H) : Q.main A ≤ 101/100*Q.normal A := by
  have hh := (normal_spec hA).old
  unfold δ at hh
  linarith only [hh,(tall_bounds hA).1]

theorem normal_short (hA : A ∈ Q.H) (hx : A ∉ Q.Hf) (hj : j ∈ Q.F) (hm : Q.X.Meet j A) :
    Q.h j < 99/100*Q.normal A :=
  no_width hA hx (height_colored hj)
    (((le_add_of_nonneg_left (ranges hj).1).trans (original hj hA hm)).trans (normal_upper hA))

theorem paired_major (hA : A ∈ Q.H) (hj : j ∈ Q.F) (hp : Q.Pair A j) : Q.major A := by
  rcases Q.labels A with h|h|h
  · exact h
  · have h₁ := side_bound hA h
    have h₂ := hp.2
    unfold δ at h₁
    unfold fineδ at h₂
    linarith only [h₁,h₂,(propsH hA).2.2.1,original hj hA hp.1,(ranges hj).1]
  · have h₁ := (normal_spec hA).hi
    have h₂ := hp.2
    unfold δ at h₁
    unfold fineδ at h₂
    linarith only [h₁,h₂,(propsH hA).2.2.1,normal_short hA h hj hp.1]

theorem pair_slack (hA : A ∈ Q.H) (hj : j ∈ Q.F) (hp : Q.Pair A j) :
    Q.u j ≤ Q.r A - Q.X.height j :=
  sub_le_sub (Price.upper (mem_inter.mpr ⟨mem_filter.mpr ⟨(propsH hA).1,hp.1⟩,
    (paired_major hA hj hp).1⟩)) le_rfl

theorem u_witness (hj : j ∈ Q.F) :
    ∃ A ∈ Q.H, Q.Pair A j ∧ Q.r A - Q.X.height j = Q.u j := by
  have h := (mem_filter.mp (chosen_J hj)).1
  obtain ⟨hn,hb⟩ := partners fine_precision h
  obtain ⟨A,hA,e⟩ := Price.attained hn
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hA
  have ha : A ∈ Q.H := subH _ _ _ _ _ h₂
  exact ⟨A,ha,⟨(mem_filter.mp h₁).2,by rw [r,e]; exact hb⟩,by rw [u,r,e]⟩

end View
end
end SAP.Quantitative.Saturation
