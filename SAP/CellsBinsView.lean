/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsRounding

@[expose] public section

/-! The geometry of a fixed coloring. The selected floor tasks are in their original vertical order. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

structure View (ι : Type) where
  P : Classes ι
  y : ι → ℝ
  D : ι → Bool
  a : Bool
  c : Choice
  hy : P.X.Fits P.s y
  hd : Position.Sides P y D

namespace View
open Tiny.Layer
variable {ι : Type} [DecidableEq ι] (Q : View ι)

abbrev X := Q.P.X
abbrev Hf := (graph Q.P Q.y Q.D fineδ).H
abbrev H := Saturation.H Q.P Q.y Q.D (widths Q.P Q.y Q.a) Q.c
abbrev S := Saturation.S Q.P Q.y Q.D Q.a Q.c
abbrev F := chosen Q.P Q.y Q.D Q.a Q.c
abbrev r := Q.P.residual
abbrev h (i : ι) := (Q.X.height i:ℝ)
abbrev b (i : ι) := inward Q.X Q.y (Q.D i) i
abbrev z (i : ι) := Q.b i + Q.h i
abbrev main (A : ι) := clearance Q.X Q.y Q.a A
abbrev other (A : ι) := clearance Q.X Q.y (!Q.a) A
abbrev normal (A : ι) := rounded Q.P Q.y Q.a A

def u (j : ι) := limit Q.P Q.Hf j - Q.X.height j
def bottom (j : ι) := pad (Q.u j) ((1-slope)*Q.b j)

variable {Q} {A i j k : ι}

theorem propsH (hA : A ∈ Q.H) : A ∈ Q.P.H ∧ A ∈ Q.P.s ∧ 0 < (Q.r A:ℝ) ∧ Q.r A ≤ Q.P.r := by
  obtain ⟨ht,hz⟩ := mem_sdiff.mp (mem_sdiff.mp hA).1
  obtain ⟨hs,hr⟩ := Classes.mem_tall ht
  exact ⟨ht,hs,Rat.cast_pos.mpr (of_not_not fun h => hz (mem_filter.mpr ⟨ht,h⟩)),hr⟩

theorem propsF (hj : j ∈ Q.F) :
    j ∈ Q.P.J ∧ j ∈ Q.P.near ∧ j ∈ Q.P.s ∧ Q.D j = Q.a := by
  obtain ⟨h,ha,_⟩ := mem_J (chosen_J hj)
  have he := (mem_filter.mp h).1
  exact ⟨h,he,Position.sub_near Q.P he,ha⟩

theorem propsS (hi : i ∈ Q.S) :
    i ∈ Q.P.S ∧ i ∈ Q.P.near ∧ i ∈ Q.P.s ∧ (2:ℝ)^1600*Q.h i < Q.z i :=
  surviving hi

omit [DecidableEq ι] in
theorem nonzero (hi : i ∈ Q.P.s) : 0 ≤ Q.b i := (inward_fits Q.hy _).bottom i hi

theorem tall_bounds (hA : A ∈ Q.H) :
    0 ≤ Q.main A ∧ 0 ≤ Q.other A ∧ Q.main A + Q.other A = Q.r A :=
  ⟨(inward_fits Q.hy _).bottom A (propsH hA).2.1,
    (inward_fits Q.hy _).bottom A (propsH hA).2.1,Price.widths Q.P Q.y Q.a A⟩

theorem original (hj : j ∈ Q.F) (hA : A ∈ Q.H) (hm : Q.X.Meet j A) :
    Q.z j ≤ Q.main A := by
  have he := Q.hd.access j (propsF hj).2.1 A (mem_filter.mpr ⟨(propsH hA).1,hm⟩)
  change Q.z j ≤ clearance Q.X Q.y (Q.D j) A at he
  rwa [(propsF hj).2.2.2] at he

theorem slack_eq (Q : View ι) (j : ι) : (Q.u j:ℝ) = slackOf Q.P Q.y Q.D j :=
  Rat.cast_sub _ _

theorem ranges (hj : j ∈ Q.F) :
    0 ≤ Q.b j ∧ Q.b j ≤ Q.u j ∧ (Q.u j:ℝ) ≤ 1/2^38*Q.h j ∧ Q.b j ≤ δ*Q.h j := by
  have ht := (mem_filter.mp (chosen_J hj)).1
  obtain ⟨h0,h1,_,h2⟩ := Price.bounds fine_precision Q.hy Q.hd ht
  have hu : (Position.unit 3999:ℝ) ≤ δ := by
    refine le_trans (Rat.cast_le.mpr (Position.unit_anti (by decide : 154 ≤ 3999))) ?_
    norm_num [Position.unit,δ]
  exact ⟨h0,by unfold u; rw [Rat.cast_sub]; exact le_sub_iff_add_le.mpr h1,
    by rw [Q.slack_eq]; exact Price.slack ht,
    h2.le.trans (mul_le_mul_of_nonneg_right hu (Q.X.height_pos j).le)⟩

theorem below (hj : j ∈ Q.F) (hk : k ∈ Q.F) (hne : j ≠ k)
    (hm : Q.X.Meet j k) (hle : Q.h j ≤ Q.h k) : Q.z j ≤ Q.b k := by
  have he := (inward_fits Q.hy Q.a).sep j (propsF hj).2.2.1 k (propsF hk).2.2.1 hne hm
  have hg (i : ι) (hi : i ∈ Q.F) : inward Q.X Q.y Q.a i = Q.b i := by
    rw [b,(propsF hi).2.2.2]
  rw [hg _ hj,hg _ hk] at he
  refine he.resolve_right (fun h => ?_)
  have hz := (ranges hj).2.2.2
  unfold δ at hz
  linarith only [h,hz,(ranges hk).1,hle,Q.X.height_pos j]

theorem separated (hj : j ∈ Q.F) (hk : k ∈ Q.F) (hne : j ≠ k)
    (hm : Q.X.Meet j k) (hle : Q.h j ≤ Q.h k) : Q.h j < ρ*Q.u k := by
  rw [Q.slack_eq]
  exact excluded hk (height_colored hj)
    (((le_add_of_nonneg_left (ranges hj).1).trans (below hj hk hne hm hle)).trans
      ((ranges hk).2.1.trans_eq (Q.slack_eq _)))

end View
end
end SAP.Quantitative.Saturation
