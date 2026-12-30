/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedWitness
public import SAP.SideWitness
public import SAP.ThirdAlgorithm

@[expose] public section

namespace SAP.Mixed
open Finset Contact Contact.Drawing Quantitative.Cutoff
open Tiny (inward_fits)
variable {ι : Type} [DecidableEq ι]
    (X : Instance ι) (k : ℕ) (s : Finset ι) {y : ι → ℝ} {D : ι → Bool}

def explicitSide (P : Classes ι) (D : ι → Bool) (a : Bool) :=
  P.J.filter fun i => D i = a

omit [DecidableEq ι] in
theorem original {P : Classes ι} (hy : P.X.Fits P.s y) (ht : 0 < P.τ)
    {i : ι} (hi : i ∈ P.J) :
    ∃ k, P.X.Active i (P.X.start k) ∧ Controls P i (P.X.start k) P.near := by
  obtain ⟨k,hk,h⟩ := witness (P := P) hy i
  obtain ⟨lt,lim⟩ := h hi
  refine ⟨k,hk,fun j hj act => ?_⟩
  have rest : j ∈ P.rest := (mem_filter.mp (mem_filter.mp hj).1).1
  exact (mul_le_mul_of_nonneg_left (lim j rest act) ht.le).trans lt.le

noncomputable section
variable (y : ι → ℝ) (D : ι → Bool) (a : Bool)
def extras := exceptional (classes X k s) (pushed X k s y) D a
def edgeLow := explicitSide (classes X k s) D a ∪ extras X k s y D a
def edgeHigh := explicitSide (classes X k s) D (!a)

theorem low_spec {i} (hi : i ∈ edgeLow X k s y D a) :
    i ∈ (classes X k s).near ∧ D i = a := by
  rcases mem_union.mp hi with h|h
  · exact ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  · exact ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2.1⟩

omit [DecidableEq ι] in
theorem upper_spec {i} (hi : i ∈ edgeHigh X k s D a) :
    i ∈ (classes X k s).near ∧ D i = (!a) :=
  ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩

theorem price :
    X.value (large (classes X k s)) + X.value (edgeLow X k s y D a) +
      X.value (edgeHigh X k s D a) = (classes X k s).rowC + X.value (extras X k s y D a) := by
  let P := classes X k s
  have hm := (third_params X k s).2.1
  have h := (large_spec (P := P) hm).2.2
  have e : X.value (explicitSide P D a) + X.value (explicitSide P D (!a)) = X.value P.J := by
    unfold Instance.value explicitSide
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases a <;> cases D i <;> simp
  have dis : Disjoint (explicitSide P D a) (extras X k s y D a) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp (mem_filter.mp hj).1).2 (mem_filter.mp (mem_filter.mp hi).1).2
  have eq : X.value (edgeLow X k s y D a) = X.value (explicitSide P D a) +
      X.value (extras X k s y D a) := sum_union dis
  rw [eq]
  change X.value (large P) + _ + X.value (explicitSide P D (!a)) =
    P.X.value P.H + P.X.value P.M + P.X.value P.J + _
  change X.value (large P) = X.value P.H + X.value P.M at h
  change _ = X.value P.H + X.value P.M + X.value P.J + _
  linarith only [e,h]

end
end SAP.Mixed
