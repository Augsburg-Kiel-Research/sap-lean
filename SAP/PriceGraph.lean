/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceEndpoints

@[expose] public section

/-! The two-sided price graph and the geometry of every retained incidence. -/
namespace SAP.Quantitative.Price
open Finset Cutoff Tiny.Layer
open Tiny (clearance inward)
open Position (unit awayNames)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (δ : ℝ)
def fraction : ℝ := 1/2^600
theorem fraction_le : fraction ≤ 1/2^49 :=
  one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))
def exceptional [DecidableEq ι] := shortNames P ∪ awayNames P y D

def graph [DecidableEq ι] : Network ι where
  left a := (P.H \ zeroMarks P).filter fun i => fraction*P.residual i ≤ clearance P.X y a i
  right a := (P.J \ exceptional P y D).filter fun j => D j = a
  pair i j := P.X.Meet j i ∧ (1-19/20*δ)*clearance P.X y (D j) i ≤ P.X.height j

variable [DecidableEq ι]
omit [DecidableEq ι] in
theorem widths (a : Bool) (i : ι) :
    clearance P.X y a i + clearance P.X y (!a) i = P.residual i := by
  cases a <;> simp [clearance,Classes.residual] <;> ring

theorem covers : (graph P y D δ).Covers P := by
  constructor
  · ext i
    simp only [graph,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    intro hi
    have h : 0 < (P.residual i:ℝ) := Rat.cast_pos.mpr (of_not_not fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
    have e : clearance P.X y false i + clearance P.X y true i = P.residual i := widths P y false i
    by_cases b : fraction*P.residual i ≤ clearance P.X y false i
    · exact .inl ⟨hi,b⟩
    exact .inr ⟨hi,by
    have f := mul_le_mul_of_nonneg_right fraction_le h.le
    linarith only [e,b,h,f]⟩
  · exact fun _ => (filter_subset _ _).trans sdiff_subset
  · exact disjoint_left.mpr fun _ hl hr =>
      Bool.false_ne_true ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hr).2)

variable {P y D δ} {a : Bool} {i j : ι}

theorem mem_left (hi : i ∈ (graph P y D δ).left a) :
    i ∈ P.H ∧ 0 < (P.residual i:ℝ) ∧ fraction*P.residual i ≤ clearance P.X y a i := by
  obtain ⟨h,f⟩ := mem_filter.mp hi
  obtain ⟨t,z⟩ := mem_sdiff.mp h
  exact ⟨t,Rat.cast_pos.mpr (of_not_not fun n => z (mem_filter.mpr ⟨t,n⟩)),f⟩

theorem dominant (hi : i ∈ (graph P y D δ).single) (ha : i ∈ (graph P y D δ).left a) :
    clearance P.X y (!a) i < fraction*P.residual i ∧
    (1-fraction)*P.residual i ≤ clearance P.X y a i := by
  have h : clearance P.X y (!a) i < fraction*P.residual i := by
    by_contra! h
    have hb : i ∈ (graph P y D δ).left (!a) := mem_filter.mpr ⟨(mem_filter.mp ha).1,h⟩
    apply (mem_sdiff.mp hi).2
    cases a
    · exact mem_inter.mpr ⟨ha,hb⟩
    · exact mem_inter.mpr ⟨hb,ha⟩
  exact ⟨h,by linarith only [h,widths P y a i]⟩

theorem mem_right (hj : j ∈ (graph P y D δ).right a) :
    j ∈ P.J ∧ D j = a ∧ inward P.X y (D j) j < (unit 4000:ℝ)*P.room j := by
  obtain ⟨h,e⟩ := mem_filter.mp hj
  obtain ⟨t,f⟩ := mem_sdiff.mp h
  exact ⟨t,e,(front t (fun h => f (mem_union_left _ h)) (fun h => f (mem_union_right _ h))).2⟩

structure Precision (δ : ℝ) : Prop where
  lo : 1/2^39 ≤ δ
  hi : δ ≤ 1/2^10

theorem partner (hd : Precision δ)
    (hi : i ∈ (graph P y D δ).H) (ha : i ∈ (graph P y D δ).left a)
    (hj : j ∈ (graph P y D δ).right a) (he : (graph P y D δ).pair i j) :
    i ∈ P.marks j ∧ (1-δ)*P.residual i ≤ (P.X.height j:ℝ) := by
  obtain ⟨ht,hr,_⟩ := mem_left ha
  have hf := (dominant ((graph P y D δ).left_end hi).1 ha).2
  obtain ⟨hm,hc⟩ := he
  rw [(mem_right hj).2.1] at hc
  have k : 1-δ ≤ (1-19/20*δ)*(1-fraction) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left fraction_le 1)
      (by linarith only [hd.hi] : 0 ≤ 1-19/20*δ))
    linarith only [hd.lo]
  refine ⟨mem_filter.mpr ⟨ht,hm⟩,(mul_le_mul_of_nonneg_right k hr.le).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hf (by linarith only [hd.hi])).trans hc

end
end SAP.Quantitative.Price
