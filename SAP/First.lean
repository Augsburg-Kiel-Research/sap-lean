/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Cutoff

@[expose] public section

/-! The finite cutoffs supply the strip comparison without assumptions
on height ratios or on the precision of task data. -/
namespace SAP.Quantitative.Cutoff
open Slit Cells
variable {ι : Type} (X : Instance ι) (k : ℕ) (s : Finset ι)

def classes : Classes ι :=
  ⟨X,s,D k * X.capacity,σ*(band k * X.capacity),σ⟩

def Retained : Prop := ∀ i ∈ s, relative X i ≤ mu k ∨ 1-relative X i ≤ R k ∨
    (d k < relative X i ∧ relative X i ≤ 1 - 2*d k)

theorem sizes (h : Retained X k s) {i : ι} (hi : i ∈ (classes X k s).rest) :
    X.height i ≤ σ^2*(band k*X.capacity) ∨
      (D k*X.capacity < X.height i ∧ X.height i ≤ X.capacity - 2*(D k*X.capacity)) := by
  obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hi
  change ¬ X.capacity - X.height i ≤ σ*(band k*X.capacity) at hn
  have hc : (0:ℝ) < X.capacity := Rat.cast_pos.mpr X.cap_pos
  rcases h i hs with small | tall | ⟨hm,hM⟩
  · left
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_mul,cast_σ,cast_band,← mul_assoc]
    exact (div_le_iff₀ hc).mp small
  · exfalso
    apply hn
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_mul,cast_σ,cast_band]
    unfold relative R at tall
    linarith only [(le_div_iff₀ hc).mp (show 1-sigma*r k ≤ (X.height i:ℝ)/X.capacity by linarith)]
  · right; constructor
    · apply (Rat.cast_lt (K := ℝ)).mp
      rw [Rat.cast_mul,cast_D]
      exact (lt_div_iff₀ hc).mp hm
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_mul,cast_D,Rat.cast_ofNat]
      linarith only [(div_le_iff₀ hc).mp hM]

theorem hypotheses (h : Retained X k s) :
    let a := D k*X.capacity
    let b := band k*X.capacity
    let u := slit k*X.capacity
    (∀ i ∈ (classes X k s).rest, X.height i ≤ X.capacity - 4*n*u) ∧
    (∀ i ∈ (classes X k s).small, X.height i ≤ u ∧
        X.height i ≤ Cells.delta η * width X.capacity a u b) := by
  obtain ⟨p,hsl,hcell⟩ := trial k X.cap_pos
  have hd : D k * X.capacity ≤ X.capacity/16 := by
    linarith only [mul_le_mul_of_nonneg_right (limit k) X.cap_pos.le]
  have hw : 4*(n:ℚ)*(slit k*X.capacity) ≤ D k*X.capacity := by
    have hn : (n:ℚ)*e = 1 := by norm_num [n,e]
    unfold slit
    linarith only [congrArg (· * (D k * X.capacity)) hn,mul_pos (pos k) X.cap_pos]
  constructor
  · intro i hi
    rcases sizes X k s h hi with h' | ⟨_,h'⟩
    · exact (h'.trans hsl).trans (by linarith only [hd,hw,p.narrow,X.cap_pos])
    · linarith only [h',hw,p.medium]
  · intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    rcases sizes X k s h h₁ with h' | ⟨h',_⟩
    · exact ⟨h'.trans hsl,h'.trans hcell⟩
    · exact (h₂ h'.le).elim

variable [Fintype ι] [DecidableEq ι]

theorem first_exists (h : Retained X k s) (hs : X.Feasible s) (ids : List ι)
    (all : ∀ i, i ∈ ids) :
    ∃ b : Answer ι, X.Valid b ∧ (1-2*e)*(classes X k s).rowA ≤ X.value b.tasks := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨p,_,_⟩ := trial k X.cap_pos
  obtain ⟨hh,ht⟩ := hypotheses X k s h
  have sub : (classes X k s).rest ⊆ s := Finset.filter_subset _ _
  obtain ⟨b,hb,hv⟩ := first_packing p ids all (hy.restrict sub) hh ht
  let P := classes X k s
  change (1-10*η)*(X.value P.M/2 + (1-e)*X.value P.small) ≤ X.value b.tasks at hv
  refine ⟨b,hb,le_trans ?_ hv⟩
  change (1-2*e)*(X.value P.M/2 + X.value P.small) ≤ _
  have h₁ : 1-2*e ≤ 1-10*η := by norm_num [η,e,n]
  have h₂ : 1-2*e ≤ (1-10*η)*(1-e) := by norm_num [η,e,n]
  linarith only [mul_le_mul_of_nonneg_right h₁ (X.value_nonneg P.M),
    mul_le_mul_of_nonneg_right h₂ (X.value_nonneg P.small)]

end SAP.Quantitative.Cutoff
