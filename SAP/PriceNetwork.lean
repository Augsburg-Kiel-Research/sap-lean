/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsHigh

@[expose] public section

/-! Only the endpoints of the transport are needed. We keep all incident
vertices, and bound the two omitted profits directly by the price inequalities. -/
namespace SAP.Quantitative.Price
open Finset Cutoff Tiny.Layer
open scoped Classical
noncomputable section
variable {ι : Type} (P : Classes ι)

def wt := share P.X P.s
theorem mono (hp : 0 < P.X.value P.s) {S T : Finset ι} (h : S ⊆ T) : wt P S ≤ wt P T :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (P.X.value_mono h)) (by norm_num))
    (Rat.cast_nonneg.mpr hp.le)

@[simp] theorem empty : wt P ∅ = 0 := by simp [wt,share,Instance.value]

variable [DecidableEq ι] {S T : Finset ι}
theorem union (h : Disjoint S T) : wt P (S ∪ T) = wt P S + wt P T := by
  simp only [wt,share,Instance.value,sum_union h,Rat.cast_add,mul_add,add_div]

theorem inclusion (S T : Finset ι) : wt P (S ∪ T) + wt P (S ∩ T) = wt P S + wt P T := by
  simp only [wt,share,Instance.value,← add_div,← mul_add,← Rat.cast_add,sum_union_inter]

theorem diff (h : S ⊆ T) : wt P (T \ S) + wt P S = wt P T := by
  simp only [wt,share,Instance.value,← add_div,← mul_add,← Rat.cast_add,sum_sdiff h]

structure Network (ι : Type) where
  left : Bool → Finset ι
  right : Bool → Finset ι
  pair : ι → ι → Prop

namespace Network
variable (G : Network ι)
def split := G.left false ∩ G.left true
def single := (G.left false ∪ G.left true) \ G.split
def neighbor (a : Bool) (U : Finset ι) :=
  (G.right a).filter fun j => ∃ i ∈ U, G.pair i j
def reach (U : Finset ι) (a : Bool) := G.neighbor a (U ∩ G.left a)
def goals (U : Finset ι) := G.reach U false ∪ G.reach U true
def H := G.single.filter fun i =>
  ∃ a : Bool, i ∈ G.left a ∧ ∃ j ∈ G.right a, G.pair i j
def J := G.goals G.single

structure Covers : Prop where
  all : G.left false ∪ G.left true = P.H \ zeroMarks P
  sub : ∀ a, G.right a ⊆ P.J
  apart : Disjoint (G.right false) (G.right true)

def Bound (d : ℝ) :=
  ∀ a, ∀ U ⊆ G.left a, wt P U ≤ wt P (G.neighbor a U) + d

theorem left_end (G : Network ι) {i : ι} (hi : i ∈ G.H) :
    i ∈ G.single ∧ ∃ a : Bool, i ∈ G.left a ∧ ∃ j ∈ G.J, j ∈ G.right a ∧ G.pair i j := by
  obtain ⟨hs,a,ha,j,hj,h⟩ := mem_filter.mp hi
  have hm : j ∈ G.reach G.single a := mem_filter.mpr ⟨hj,i,mem_inter.mpr ⟨hs,ha⟩,h⟩
  refine ⟨hs,a,ha,j,?_,hj,h⟩
  cases a
  · exact mem_union_left _ hm
  · exact mem_union_right _ hm

theorem right_end (G : Network ι) {j : ι} (hj : j ∈ G.J) :
    ∃ a : Bool, j ∈ G.right a ∧ ∃ i ∈ G.H, i ∈ G.left a ∧ G.pair i j := by
  have aux (a : Bool) (h : j ∈ G.reach G.single a) :
      j ∈ G.right a ∧ ∃ i ∈ G.H, i ∈ G.left a ∧ G.pair i j := by
    obtain ⟨e,i,hi,rel⟩ := mem_filter.mp h
    obtain ⟨hs,ha⟩ := mem_inter.mp hi
    exact ⟨e,i,mem_filter.mpr ⟨hs,a,ha,j,e,rel⟩,ha,rel⟩
  exact (mem_union.mp hj).elim (fun h => ⟨false,aux false h⟩) (fun h => ⟨true,aux true h⟩)

theorem subH (cover : G.Covers P) : G.H ⊆ P.H :=
  fun i hi => (mem_sdiff.mp (cover.all ▸ (mem_sdiff.mp (G.left_end hi).1).1 :
    i ∈ P.H \ zeroMarks P)).1

theorem subJ (cover : G.Covers P) : G.J ⊆ P.J := by
  intro j hj
  obtain ⟨a,hs,_⟩ := G.right_end hj
  exact cover.sub a hs

end Network
end
end SAP.Quantitative.Price
