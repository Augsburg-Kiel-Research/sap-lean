/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Strip
public import SAP.QuantitativeLeaves

@[expose] public section

/-! The comparison partition of an actual selected family. The algorithms
do not get this partition as input. All size thresholds are in the original
units except for the dimensionless relative cutoff τ. -/
namespace SAP
open Finset

structure Classes (ι : Type) where
  X : Instance ι
  s : Finset ι
  d : ℚ
  r : ℚ
  τ : ℚ

namespace Classes
variable {ι : Type} (P : Classes ι)

def H := P.s.filter fun i => P.X.capacity - P.X.height i ≤ P.r
def rest := P.s.filter fun i => ¬ P.X.capacity - P.X.height i ≤ P.r
def M := Slit.med P.X P.d P.rest
def small := Slit.tiny P.X P.d P.rest
def marks (i : ι) := P.H.filter fun j => P.X.Meet i j
def I := P.small.filter fun i => ¬(P.marks i).Nonempty
def near := P.small.filter fun i => (P.marks i).Nonempty
def residual (i : ι) := P.X.capacity - P.X.height i
def room (i : ι) := if h : (P.marks i).Nonempty then (P.marks i).inf' h P.residual
  else P.X.capacity
def J := P.near.filter fun i => P.τ * P.room i < P.X.height i
def S := P.near.filter fun i => ¬ P.τ * P.room i < P.X.height i

theorem tall_rest : P.X.value P.H + P.X.value P.rest = P.X.value P.s :=
  sum_filter_add_sum_filter_not _ _ _

theorem med_small : P.X.value P.M + P.X.value P.small = P.X.value P.rest :=
  Slit.value_split _ _ _

theorem near_far : P.X.value P.near + P.X.value P.I = P.X.value P.small :=
  sum_filter_add_sum_filter_not _ _ _

theorem split_near : P.X.value P.J + P.X.value P.S = P.X.value P.near :=
  sum_filter_add_sum_filter_not _ _ _

theorem parts : P.X.value P.H + P.X.value P.M + P.X.value P.I +
    P.X.value P.J + P.X.value P.S = P.X.value P.s := by
  linarith only [P.tall_rest,P.med_small,P.near_far,P.split_near]

def rowA := P.X.value P.M/2 + P.X.value P.small
def rowB := P.X.value P.H + P.X.value P.M/2 + P.X.value P.I + P.X.value P.S
def rowC := P.X.value P.H + P.X.value P.M + P.X.value P.J

theorem rows : P.rowA + P.rowB + P.rowC = 2 * P.X.value P.s := by
  unfold rowA rowB rowC
  linarith only [P.parts,P.near_far,P.split_near]

noncomputable def mass (h : 0 < P.X.value P.s) : Quantitative.Mass where
  H := 3 * (P.X.value P.H:ℝ) / P.X.value P.s
  M := 3 * (P.X.value P.M:ℝ) / P.X.value P.s
  I := 3 * (P.X.value P.I:ℝ) / P.X.value P.s
  J := 3 * (P.X.value P.J:ℝ) / P.X.value P.s
  S := 3 * (P.X.value P.S:ℝ) / P.X.value P.s
  nonneg := div_nonneg (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr (P.X.value_nonneg _)))
    (Rat.cast_nonneg.mpr h.le)
  total := by
    have e := congrArg (fun z : ℚ => (z:ℝ)) P.parts
    simp only [Rat.cast_add] at e
    simp only [← add_div,← mul_add,e]
    exact mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr h.ne')

theorem rows_bound {Z γ ε opt : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1) (hg : 0 ≤ γ)
    (hg' : γ ≤ ε/100) (ho : 0 ≤ opt) (hp : (1-2*γ)*opt ≤ P.X.value P.s)
    (ha : (1-6*γ)*P.rowA ≤ Z) (hb : (1-6*γ)*P.rowB ≤ Z) (hc : (1-6*γ)*P.rowC ≤ Z) :
    opt ≤ (3/2+ε)*Z := by
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1-6*γ by linarith)
  have he := congrArg (fun a => (1-6*γ)*a) P.rows
  have hz : 2*(1-8*γ)*opt ≤ 3*Z := by
    linarith only [ha,hb,hc,he,h,mul_nonneg (sq_nonneg γ) ho]
  have e : 3 ≤ (3/2+ε)*(2*(1-8*γ)) := by
    nlinarith [mul_nonneg hg (sub_nonneg.mpr hε')]
  linarith only [mul_le_mul_of_nonneg_right e ho,
    mul_le_mul_of_nonneg_left hz (show 0 ≤ 3/2+ε by linarith)]

theorem witness {i : ι} (hi : i ∈ P.near) :
    ∃ j ∈ P.marks i, P.residual j = P.room i := by
  have hn := (mem_filter.mp hi).2
  rw [room,dite_eq_left hn]
  exact (exists_mem_eq_inf' hn P.residual).imp (fun _ h => ⟨h.1,h.2.symm⟩)

theorem minimum {i j : ι} (hj : j ∈ P.marks i) : P.room i ≤ P.residual j := by
  rw [room,dite_eq_left (show (P.marks i).Nonempty from ⟨j,hj⟩)]
  exact inf'_le _ hj

end Classes
end SAP
