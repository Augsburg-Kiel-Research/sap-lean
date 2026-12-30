/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerData

@[expose] public section

/-!
Pair witnesses and the positions before displacement.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}

theorem propsF (hj : j ∈ Q.floor) : j ∈ Q.J ∧ Q.D j = Q.a := mem_filter.mp hj

theorem ranges (hj : j ∈ Q.J) :
    0 ≤ Q.b j ∧ Q.b j ≤ Q.u j ∧ 0 ≤ Q.u j ∧ Q.u j ≤ 1/2^38 * Q.h j := by
  obtain ⟨hl,hu,_⟩ := Price.bounds fine_precision Q.hy Q.hd hj
  have hh : Q.b j ≤ Q.u j := by
    rw [u,Rat.cast_sub]
    exact le_sub_iff_add_le.mpr hu
  refine ⟨hl,hh,Rat.cast_nonneg.mp (hl.trans hh),Rat.cast_le (K := ℝ) |>.mp ?_⟩
  unfold u
  push_cast
  exact Price.slack hj

theorem pair_major (hA : A ∈ Q.H) (hj : j ∈ Q.floor) (hp : Q.Pair A j) :
    Q.major A := by
  by_contra hn
  have hh := access (propsJ (propsF hj).1).2.1 hA hp.1
  rw [(propsF hj).2] at hh
  have hu := Rat.cast_le (K := ℝ) |>.mpr hp.2
  unfold κ at hu
  push_cast at hu
  have hr := Rat.cast_pos (K := ℝ) |>.mpr (propsH hA).2.2.1
  unfold z at hh
  have hx := (minor hA hn).trans_le (mul_le_mul_of_nonneg_right fraction_le hr.le)
  linarith only [hr,hu,hh,hx,(ranges (propsF hj).1).1]

theorem u_witness (hj : j ∈ Q.J) :
    ∃ A ∈ Q.H, Q.Pair A j ∧ Q.r A - Q.h j = Q.u j := by
  obtain ⟨hn,hb⟩ := partners fine_precision hj
  obtain ⟨A,hA,e⟩ := Price.attained hn
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hA
  have hh : (1-1/2^39)*Q.r A ≤ Q.h j := by
    apply Rat.cast_le (K := ℝ) |>.mp
    unfold r
    rw [e]
    push_cast
    exact hb
  refine ⟨A,h₂,⟨(mem_filter.mp h₁).2,?_⟩,by rw [u,r,e]⟩
  exact (mul_le_mul_of_nonneg_right (by norm_num [κ] : (1-κ) ≤ 1-1/2^39)
    (propsH h₂).2.2.1.le).trans hh

theorem u_le (hA : A ∈ Q.H) (hm : Q.X.Meet j A) :
    Q.u j ≤ Q.r A - Q.h j := sub_le_sub (s_upper hA hm) le_rfl

theorem shorter (hj : j ∈ Q.floor) (hk : k ∈ Q.floor) (hne : j ≠ k)
    (hm : Q.X.Meet j k) (hle : Q.h j ≤ Q.h k) : Q.h j ≤ Q.u k := by
  have gj := (propsF hj).1
  have gk := (propsF hk).1
  have he := (inward_fits Q.hy Q.a).sep j (propsJ gj).2.2 k (propsJ gk).2.2 hne hm
  have hh : Q.z j ≤ Q.b k ∨ Q.z k ≤ Q.b j := by
    unfold z b
    rw [(propsF hj).2,(propsF hk).2]
    exact he
  rcases hh with hh|hh
  · exact Rat.cast_le (K := ℝ) |>.mp (((le_add_of_nonneg_left (ranges gj).1).trans hh).trans
      (ranges gk).2.1)
  have hu : Q.h k ≤ Q.u j := Rat.cast_le (K := ℝ) |>.mp
    (((le_add_of_nonneg_left (ranges gk).1).trans hh).trans (ranges gj).2.1)
  linarith only [hu,hle,(ranges gj).2.2.2,Q.X.pos j]

theorem lower (hi : i ∈ Q.side Q.a) (hj : j ∈ Q.floor) (hm : Q.X.Meet i j) :
    Q.h j ≤ Q.s i ∨ (1-1/2^37)*Q.s i ≤ Q.u j := by
  have si := side_in hi
  have gj := (propsF hj).1
  have he : i ≠ j := by
    rintro rfl
    exact (mem_filter.mp (propsS si).1).2 (mem_filter.mp (propsJ gj).1).2
  have hh : Q.z i ≤ Q.b j ∨ Q.z j ≤ Q.b i := by
    unfold z b
    rw [side_dir hi,(propsF hj).2]
    exact (inward_fits Q.hy Q.a).sep i (propsS si).2.2.1 j (propsJ gj).2.2 he hm
  rcases hh with hh|hh
  · right
    apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    exact (propsS si).2.2.2.2.trans ((le_add_of_nonneg_right
      (Q.X.height_pos i).le).trans (hh.trans (ranges gj).2.1))
  · left
    exact Rat.cast_le (K := ℝ) |>.mp ((le_add_of_nonneg_left (ranges gj).1).trans
      (hh.trans ((le_add_of_nonneg_right (Q.X.height_pos i).le).trans (boundsS si).2.2)))

theorem pair_height (hi : i ∈ Q.side Q.a) (hj : j ∈ Q.floor) (hA : A ∈ Q.H)
    (hm : Q.X.Meet i A) (hn : Q.X.Meet i j) (hp : Q.Pair A j)
    (hc : Q.r A - Q.h j < Q.s i/2) :
    (1-κ)*Q.s i ≤ Q.h j ∧ Q.h j ≤ Q.s i := by
  have hs := (boundsS (side_in hi)).1
  refine ⟨(mul_le_mul_of_nonneg_left (s_upper hA hm) (by norm_num [κ] : 0 ≤ 1-κ)).trans
    hp.2,(lower hi hj hn).resolve_right (fun h => ?_)⟩
  linarith only [h,hs,hc,u_le hA hp.1]

end Data
end
end SAP.Quantitative.Owner
