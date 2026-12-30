/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerBridge

@[expose] public section

/-! # The standardized column and the scaled Hessian -/

namespace SAP.Lower
open Finset Cube Sampler
noncomputable section

def cov (i j : Fin 4) : ℝ := if i = j then 1 else -1/6
def shock (a : Atom) (i : Fin 4) := chi (atomBit a i)

theorem shock_mean (i : Fin 4) : (avg fun a => shock a i) = 0 := by
  unfold shock
  rw [atom_expect i chi]
  norm_num [chi]
  ring

theorem shock_cov (i j : Fin 4) :
    (avg fun a => shock a i * shock a j) = cov i j := by
  have he : (√10 : ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
  by_cases hij : i = j
  · subst j
    unfold shock
    rw [atom_expect i (fun b => chi b * chi b)]
    norm_num [chi,cov]
    field_simp
    linarith
  have hm : ∀ k : Fin 4, ∀ r : Fin 5,
      shock (.inr (k,r)) i * shock (.inr (k,r)) j =
      2/5 - (if k = i then 7/5 else 0) - (if k = j then 7/5 else 0) := by
    intro k r
    by_cases h : k = i
    · subst k
      norm_num [shock,atomBit,Column.bit,column,hij,chi]
      field_simp;linarith
    · by_cases h' : k = j
      · subst k
        norm_num [shock,atomBit,Column.bit,column,h,chi]
        field_simp;linarith
      · norm_num [shock,atomBit,Column.bit,column,h,h',chi]
        field_simp;linarith
  have h1 : shock (.inl ()) i * shock (.inl ()) j = 5/2 := by
    norm_num [shock,atomBit,Column.bit,column,chi]
    field_simp;linarith
  unfold avg
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [hm,sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_sub_distrib]
  norm_num [h1,Atom,cov,hij]

theorem scaled_psd (A : Fin 4 → Fin 4 → ℝ) (r : Quad)
    (hr : ∀ i, 0 < r i) (hs : ∀ i j, A i j = A j i)
    (ho : ∀ i j, i ≠ j → A i j ≤ 0) (hz : ∀ i, ∑ j, A i j * r j = 0) (v : Quad) :
    0 ≤ ∑ i, ∑ j, A i j * v i * v j := by
  let x := fun i => v i / r i
  have hzero : (∑ i, ∑ j, A i j * r i * r j * x i ^ 2) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have he : ∀ j, A i j*r i*r j*x i^2 = (A i j*r j) * (r i*x i^2) := by intro;ring
    simp only [he,←sum_mul,hz,zero_mul]
  have hsecond : (∑ i, ∑ j, A i j * r i * r j * x j ^ 2) = 0 := by
    rw [sum_comm]
    refine Eq.trans ?_ hzero
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  have he : (∑ i, ∑ j, A i j*r i*r j*(x i-x j)^2) =
      (∑ i, ∑ j, A i j*r i*r j*x i^2) + (∑ i, ∑ j, A i j*r i*r j*x j^2)
      - 2*∑ i, ∑ j, A i j*v i*v j := by
    simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hi := hr i
    have hj := hr j
    unfold x
    field_simp
    ring
  have hl : (∑ i, ∑ j, A i j*r i*r j*(x i-x j)^2) ≤ 0 := by
    refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (ho i j hij) (hr i).le)
          (hr j).le) (sq_nonneg _)
  linarith

end
end SAP.Lower
