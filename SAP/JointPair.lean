/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointOrder
public import SAP.CellsSaturation
public import SAP.OuterChoice

@[expose] public section

/-! Threshold pairs are tested at common input start times. Removing all
such tasks gives a strict bound at every simultaneous slot. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

structure Valid (B : ℚ) : Prop where
  unit : 1 ≤ B
  high : 100*B+1 ≤ 2^1600

def K : ℚ := 2^1400

theorem k_valid : Valid K := by
  refine ⟨one_le_pow₀ (by norm_num),?_⟩
  have h : 1 ≤ K := one_le_pow₀ (by norm_num)
  apply le_trans (b := 2^7*K) (by linarith only [h])
  rw [K,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

structure Pair (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (B : ℚ) (i j A k : ι) : Prop where
  tall : A ∈ (graph P y D fineδ).H
  neighbor : j ∈ (graph P y D fineδ).J
  here : P.X.Active i (P.X.start k)
  large : P.X.Active A (P.X.start k)
  small : P.X.Active j (P.X.start k)
  slack : P.residual A - P.X.height j ≤ B * P.X.height i

noncomputable def deleted (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (B : ℚ) (a : Bool) :=
  (T P y D a).filter fun i => ∃ j A k, Pair P y D B i j A k

noncomputable def retained (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (B : ℚ) (a : Bool) :=
  T P y D a \ deleted P y D B a

omit [DecidableEq ι] in
theorem triple {X : Instance ι} {t : ℚ}
    (hi : X.Active i t) (ha : X.Active A t) (hj : X.Active j t) :
    ∃ k, X.Active i (X.start k) ∧ X.Active A (X.start k) ∧ X.Active j (X.start k) := by
  rcases le_total (X.start i) (X.start j) with h|h
  · rcases le_total (X.start j) (X.start A) with l|l
    · exact ⟨A,⟨h.trans l,ha.1.trans_lt hi.2⟩,⟨le_rfl,X.valid A⟩,l,ha.1.trans_lt hj.2⟩
    · exact ⟨j,⟨h,hj.1.trans_lt hi.2⟩,⟨l,hj.1.trans_lt ha.2⟩,le_rfl,X.valid j⟩
  · rcases le_total (X.start i) (X.start A) with l|l
    · exact ⟨A,⟨l,ha.1.trans_lt hi.2⟩,⟨le_rfl,X.valid A⟩,h.trans l,ha.1.trans_lt hj.2⟩
    · exact ⟨i,⟨le_rfl,X.valid i⟩,⟨l,hi.1.trans_lt ha.2⟩,h,hi.1.trans_lt hj.2⟩

theorem strict {t : ℚ} (hi : i ∈ retained P y D B a) (hj : j ∈ (graph P y D fineδ).J)
    (hA : A ∈ (graph P y D fineδ).H) (li : P.X.Active i t)
    (lj : P.X.Active j t) (lA : P.X.Active A t) :
    B * P.X.height i < P.residual A - P.X.height j := by
  obtain ⟨k,hi',ha',hj'⟩ := triple li lA lj
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hi
  exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨ht,j,A,k,hA,hj,hi',ha',hj',h⟩)

theorem volume (hp : 0 < P.X.value P.s) (B : ℚ) (a : Bool) (y : ι → ℝ) (D : ι → Bool) :
    wt P (retained P y D B a) + wt P (deleted P y D B a) = wt P (T P y D a) ∧
    wt P (retained P y D B a) ≤ wt P (T P y D a) :=
  ⟨Price.diff P (filter_subset _ _),Price.mono P hp sdiff_subset⟩

end SAP.Joint
