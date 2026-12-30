/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointPair

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

theorem tall_side (hs : Sides P y D) (A : ι) (hi : i ∈ T P y D a)
    (ht : A ∈ P.H) (hm : P.X.Meet i A) :
    inward P.X y a i + P.X.height i ≤ inward P.X y a A := by
  obtain ⟨hl,ha,_⟩ := mem_T hi
  rw [← ha]
  exact hs.access _ (mem_filter.mp hl).1 A (mem_filter.mpr ⟨ht,hm⟩)

theorem far (h : Valid B) (hi : i ∈ T P y D a) :
    100*(B:ℝ)*P.X.height i < inward P.X y a i := by
  obtain ⟨_,ha,ht,_⟩ := mem_T hi
  rw [ha] at ht
  have hc := Rat.cast_le (K := ℝ) |>.mpr h.high
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] at hc
  have hl := (mul_le_mul_of_nonneg_right hc (P.X.height_pos i).le).trans_lt ht
  rw [add_mul,one_mul] at hl
  exact lt_of_add_lt_add_right hl

variable (h : Pair P y D B i j A k)

include h

theorem Pair.full : A ∈ P.H := (graph P y D fineδ).subH _ (covers _ _ _ _) h.tall
theorem Pair.explicit : j ∈ P.J := (graph P y D fineδ).subJ _ (covers _ _ _ _) h.neighbor

theorem Pair.within (hy : P.X.Fits P.s y) (hs : Sides P y D) {l : ι}
    (hl : l ∈ T P y D a) (act : P.X.Active l (P.X.start k)) :
    inward P.X y a l + P.X.height l ≤ (P.X.height j:ℝ) + B*P.X.height i := by
  have hu := (inward_fits hy a).top A (Classes.mem_tall h.full).1
  have he := Rat.cast_le (K := ℝ) |>.mpr h.slack
  rw [Classes.residual,Rat.cast_sub,Rat.cast_sub,Rat.cast_mul] at he
  linarith only [hu,he,tall_side hs A hl h.full (P.X.meet_of_active act h.large)]

theorem Pair.wide (hy : P.X.Fits P.s y) (hs : Sides P y D) (vb : Valid B)
    (hi : i ∈ T P y D a) : 98*(B:ℝ)*P.X.height i < (P.X.height j:ℝ) := by
  have hh : 0 < (B:ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one vb.unit)
  linarith only [h.within hy hs hi h.here,far vb hi,
    mul_pos hh (P.X.height_pos i),P.X.height_pos i]

theorem Pair.base (hy : P.X.Fits P.s y) (hs : Sides P y D) (vb : Valid B)
    (hi : i ∈ T P y D a) :
    inward P.X y a j + P.X.height j ≤ inward P.X y a i ∧
    inward P.X y a j ≤ B*P.X.height i := by
  have hn := (mem_filter.mp h.explicit).1
  have ht := (mem_filter.mp (mem_T hi).1).1
  have f := inward_fits hy a
  have tj := sub_near P hn
  have ta := (Classes.mem_tall h.full).1
  have ij : j ≠ i := by rintro rfl; exact Outer.not_joint (mem_T hi).1 h.explicit
  have ja := Classes.distinct (mem_filter.mp (mem_filter.mp hn).1).1 h.full
  have ha := tall_side hs A hi h.full (P.X.meet_of_active h.here h.large)
  have he := Rat.cast_le (K := ℝ) |>.mpr h.slack
  rw [Classes.residual,Rat.cast_sub,Rat.cast_sub,Rat.cast_mul] at he
  have hh : 0 < (B:ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one vb.unit)
  have hu : (B:ℝ)*P.X.height i < inward P.X y a i + P.X.height i := by
    linarith only [far vb hi,mul_pos hh (P.X.height_pos i),P.X.height_pos i]
  have low := (f.sep j tj A ta ja (P.X.meet_of_active h.small h.large)).resolve_right
    (by intro l; linarith only [l,hu,ha,he,f.top j tj])
  have ub : inward P.X y a j ≤ B*P.X.height i := by linarith only [he,low,f.top A ta]
  exact ⟨(f.sep j tj i (sub_near P ht) ij (P.X.meet_of_active h.small h.here)).resolve_right
    (fun e => hu.not_ge (e.trans ub)),ub⟩

end SAP.Joint
