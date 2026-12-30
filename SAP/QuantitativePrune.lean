/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeExceptions

@[expose] public section

/-!
# Removing the unmarked and long tasks

The no-mark comparison is needed only for a constant pair of row tasks
throughout each lifetime. After these deletions, every remaining task
has a positive mark count and a bounded number of spine neighbors.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (rows : Answer ι) (all s : Finset ι)

def ConstantPair (i : ι) : Prop :=
  ∃ j k, j ≠ k ∧ ∀ t, X.Active i t → live X rows t = {j,k}

structure Bounded (u : Finset ι) : Prop where
  subset : u ⊆ s
  marked : ∀ i ∈ u, ∃ t ∈ samples X all rows, X.Active i t
  opposite : ∀ i ∈ u, Opposite X rows i
  short : ∀ i ∈ u, (touched X rows i).card ≤ 2^27

variable {X rows all s} {scale : ℝ} {u : Finset ι}

theorem Low.prune (h : Low X rows s scale) (hu : u ⊆ s) (ha : u ⊆ all)
    (pair : ∀ v ⊆ u, (∀ i ∈ v, ConstantPair X rows i) → scale*(X.value v:ℝ) ≤ 4*E) :
    ∃ z, Bounded X rows all u z ∧
      scale*((X.value u:ℝ)-X.value z) ≤
        4*E/oneSide + 4*(2*E + 6/spinePeriod)/oneSide + 4*E := by
  classical
  let f := Opposite X rows
  let g (i : ι) := (touched X rows i).card ≤ 2^27
  let k (i : ι) := 1 ≤ markCount X all rows i
  let v := u.filter f
  let w := v.filter g
  let z := w.filter k
  let v' := u.filter (fun i => ¬ f i)
  let w' := v.filter (fun i => ¬ g i)
  let z' := w.filter (fun i => ¬ k i)
  have vs : v ⊆ u := filter_subset _ _
  have ws : w ⊆ v := filter_subset _ _
  have zs : z ⊆ w := filter_subset _ _
  have vz : z' ⊆ w := filter_subset _ _
  have zw : z ⊆ v := zs.trans ws
  have he : ∀ i ∈ v, Opposite X rows i := fun _ hi => (mem_filter.mp hi).2
  have hl : scale*(X.value v':ℝ) ≤ 4*E/oneSide :=
    h.plain ((filter_subset _ _).trans hu) (fun _ hi => (mem_filter.mp hi).2)
  have hh : scale*(X.value w':ℝ) ≤ 4*(2*E+6/spinePeriod)/oneSide :=
    h.long ((filter_subset _ _).trans (vs.trans hu))
      (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2) (fun i hi => he i (mem_filter.mp hi).1)
  have hp : scale*(X.value z':ℝ) ≤ 4*E := by
    refine pair z' (vz.trans (ws.trans vs)) ?_
    intro i hi
    have hv := ws (vz hi)
    obtain ⟨j,l,hj,hk,hn⟩ := he i hv
    have hm : markCount X all rows i = 0 := Nat.eq_zero_of_not_pos (mem_filter.mp hi).2
    have ne : j ≠ l := fun e => hn (by rw [e])
    exact ⟨j,l,ne,no_mark_pair h.flush (ha (vs hv)) hm (width_slack X rows i)
      hj.danger hk.danger ne⟩
  have ev : X.value v + X.value v' = X.value u := sum_filter_add_sum_filter_not _ _ _
  have ew : X.value w + X.value w' = X.value v := sum_filter_add_sum_filter_not _ _ _
  have ez : X.value z + X.value z' = X.value w := sum_filter_add_sum_filter_not _ _ _
  refine ⟨z,⟨zw.trans vs,fun i hi => (mark_iff X all rows i).mp (mem_filter.mp hi).2,
    fun i hi => he i (zw hi),fun _ hi => (mem_filter.mp (zs hi)).2⟩,?_⟩
  rw [← ev,← ew,← ez,Rat.cast_add,Rat.cast_add,Rat.cast_add]
  linarith only [hl,hh,hp]

noncomputable def pruningBudget : ℝ :=
  4*E/oneSide + 4*(2*E + 6/spinePeriod)/oneSide + 4*E

noncomputable def densityBudget : ℝ := 4*E*116 + 2*E*116*(12000+32000)

theorem total_budget : 4*E/oneSide + pruningBudget + densityBudget = deletions := by
  unfold pruningBudget densityBudget deletions
  ring

end SAP.Quantitative.Rows
