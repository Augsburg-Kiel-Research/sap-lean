/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerAverage

@[expose] public section

/-! # Mean and rejection probability of an enumerated list -/

namespace SAP.Lower.Enumeration
open Finset
noncomputable section

variable {Ω X : Type} [Fintype Ω] [Fintype X] (q : Ω → Fin 4 → X) (a : Finset ℕ)

def indicator (x : X) : ℝ := if code x ∈ a then 1 else 0

theorem mean_eq :
    (tests q).μ a = avg fun r => avg fun j => indicator a (q r j) := by
  let e := (Fintype.equivFin (Ω × Fin 4)).symm
  have he := avg.equiv e (fun p => indicator a (q p.1 p.2))
  rw [avg.prod] at he
  rw [←he]
  unfold Tests.μ Tests.opened avg
  rw [card_filter,Nat.cast_sum,div_eq_mul_inv,Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change ((if code (q (e i).1 (e i).2) ∈ a then 1 else 0 : ℕ) : ℝ) = _
  simp [indicator]

theorem rejected_iff (r : Ω) :
    (Fintype.equivFin Ω) r ∈ (tests q).rejected a ↔ ∀ j, code (q r j) ∈ a := by
  let e := Fintype.equivFin (Ω × Fin 4)
  constructor
  · intro h j
    have hm := (tests q).rejected_open h (i := e (r,j)) (by simp [tests,e])
    simpa [tests,e] using hm
  · intro h
    let k := (Fintype.equivFin Ω) r
    have he : ((tests q).opened a).filter (fun i => (tests q).rank i = k) =
        univ.filter (fun i => (tests q).rank i = k) := by
      refine Subset.antisymm (filter_subset_filter _ (subset_univ _)) ?_
      intro i hi
      have hk := (mem_filter.mp hi).2
      have hr : (e.symm i).1 = r := (Fintype.equivFin Ω).injective hk
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hk⟩
      change code (q (e.symm i).1 (e.symm i).2) ∈ a
      rw [hr]
      exact h _
    exact mem_filter.mpr ⟨mem_univ _,(congrArg Finset.card he).trans ((tests q).four k)⟩

theorem rejection_eq :
    (tests q).R a = avg fun r => ∏ j, indicator a (q r j) := by
  let e := Fintype.equivFin Ω
  have he : ((tests q).rejected a).card = ∑ r : Ω,
      if (∀ j, code (q r j) ∈ a) then 1 else 0 := by
    have hc := e.sum_comp (fun i => if i ∈ (tests q).rejected a then (1:ℕ) else 0)
    simp only [e,rejected_iff] at hc
    rw [hc,←card_filter]
    simp
  unfold Tests.R avg
  rw [he,Nat.cast_sum,div_eq_mul_inv]
  congr 1
  exact sum_congr rfl fun r _ => by simp [indicator,Fintype.prod_ite_zero]

end
end SAP.Lower.Enumeration
