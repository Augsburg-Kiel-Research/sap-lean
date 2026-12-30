/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceRoom

@[expose] public section

/-!
# Sets in the saturation comparison

The two price endpoints are frozen before the random choice of a
height scale. In particular a task with no remaining neighbor cannot
be charged to a side.
-/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} (P : Classes ι) (y : ι → ℝ) (D : ι → Bool)

def prelim := P.S.filter fun i =>
  inward P.X y (D i) i + P.X.height i ≤ (2:ℝ)^1600 * P.X.height i

variable [DecidableEq ι] (a : Bool)

def T := (P.S \ prelim P y D).filter fun i => D i = a ∧
  (live P (graph P y D fineδ).H i).Nonempty ∧
  (limit P (graph P y D fineδ).H i : ℝ) ≤ (1+1/2^37) * inward P.X y (D i) i

def J := (graph P y D fineδ).J.filter fun j => D j = a

theorem J_sum :
    wt P (J P y D a) + wt P (J P y D (!a)) = wt P (graph P y D fineδ).J := by
  have dis : Disjoint (J P y D a) (J P y D (!a)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    have e := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2
    cases a <;> contradiction
  rw [← Price.union P dis]
  congr 1
  ext i
  cases a <;> cases h : D i <;> simp [J,h]

theorem T_sum (hp : 0 < P.X.value P.s) :
    wt P (T P y D a) + wt P (T P y D (!a)) ≤ wt P P.S := by
  have dis : Disjoint (T P y D a) (T P y D (!a)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    have e := (mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hi').2.1
    cases a <;> contradiction
  rw [← Price.union P dis]
  exact Price.mono P hp (union_subset ((filter_subset _ _).trans sdiff_subset)
    ((filter_subset _ _).trans sdiff_subset))

variable {P y D a} {i j : ι}

theorem mem_T (hi : i ∈ T P y D a) :
    i ∈ P.S ∧ D i = a ∧
    (2:ℝ)^1600 * P.X.height i < inward P.X y (D i) i + P.X.height i ∧
    (live P (graph P y D fineδ).H i).Nonempty ∧
    (1-1/2^37) * (limit P (graph P y D fineδ).H i : ℝ) ≤ inward P.X y (D i) i := by
  obtain ⟨h,ha,hl,hb⟩ := mem_filter.mp hi
  obtain ⟨hs,hd⟩ := mem_sdiff.mp h
  have ht := lt_of_not_ge (fun hp => hd (mem_filter.mpr ⟨hs,hp⟩))
  refine ⟨hs,ha,ht,hl,?_⟩
  have hz := le_mul_of_one_le_left (Rat.cast_pos (K := ℝ) |>.mpr (P.X.pos i)).le (show 1 ≤ (2:ℝ)^1600 from one_le_pow₀ (by norm_num))
  have he : 0 < inward P.X y (D i) i := by linarith only [hz.trans_lt ht]
  linarith only [he,hb]

theorem mem_J (hj : j ∈ J P y D a) :
    j ∈ P.J ∧ D j = a ∧ (live P (graph P y D fineδ).H j).Nonempty := by
  obtain ⟨h,e⟩ := mem_filter.mp hj
  exact ⟨(graph P y D fineδ).subJ _ (covers P y D fineδ) h,e,(partners fine_precision h).1⟩

theorem forced {U : Finset ι}
    (hu : (graph P y D fineδ).H ⊆ U)
    (hi : i ∈ P.S \ prelim P y D) (ha : D i = a)
    (hl : (live P U i).Nonempty)
    (hc : (limit P U i : ℝ) ≤ (1+1/2^37)*inward P.X y (D i) i)
    (hm : ∀ A ∈ live P U i, P.residual A = limit P U i → A ∈ (graph P y D fineδ).H) :
    i ∈ T P y D a ∧ limit P (graph P y D fineδ).H i = limit P U i := by
  obtain ⟨A,hA,h⟩ := attained hl
  have hB : A ∈ live P (graph P y D fineδ).H i :=
    mem_inter.mpr ⟨(mem_inter.mp hA).1,hm _ hA h⟩
  have hn := show (live P (graph P y D fineδ).H i).Nonempty from ⟨A,hB⟩
  obtain ⟨B,hC,h'⟩ := attained hn
  obtain ⟨hD,hE⟩ := mem_inter.mp hC
  have hF : B ∈ live P U i := mem_inter.mpr ⟨hD,hu hE⟩
  have e := le_antisymm ((upper hB).trans_eq h) ((upper hF).trans_eq h')
  exact ⟨mem_filter.mpr ⟨hi,ha,hn,by rwa [e]⟩,e⟩

end
end SAP.Quantitative.Saturation
