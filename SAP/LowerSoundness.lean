/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPartition
public import SAP.LowerTransfer

@[expose] public section

/-!
# Soundness of the storage gadget

Starting with an arbitrary feasible set and real addresses, build the
partition by the dividers that have both guards. Charge each position
internal to a gap to one missing job. Only the averaged No promise on the
given list and its replication and ordering hypotheses are needed.
-/

namespace SAP.Lower.Gadget
open Finset

variable {n m P : ℕ}

namespace Positioned

variable {G : Gadget n m P} (A : Positioned G)

theorem cuts_count : A.cuts.card = A.fixedBars.card+1 := by
  have h : 0 ∉ A.fixedBars.image label := by simp [label]
  rw [cuts,card_insert_of_notMem h,card_image_of_injective _ label_inj]

theorem cells_count : ∑ i, (A.cells i).card = n := by
  have hd : (↑(univ : Finset A.cuts) : Set A.cuts).PairwiseDisjoint A.cells :=
    fun i _ j _ h => A.cells_disjoint i j h
  rw [← card_biUnion hd,A.cover,Nat.card_Icc]
  omega

theorem internal_count :
    ∑ i, (((A.cells i).card-1 : ℕ) : ℚ) = (n : ℚ)-1-A.fixedBars.card := by
  have he (i) : (((A.cells i).card-1 : ℕ) : ℚ) = (A.cells i).card-1 := by
    rw [Nat.cast_sub (card_pos.mpr (A.cells_nonempty i)),Nat.cast_one]
  simp only [he,sum_sub_distrib,← Nat.cast_sum,A.cells_count,sum_const,card_univ,
    Fintype.card_coe,A.cuts_count]
  ring

theorem net_eq (i : A.cuts) :
    A.partition.net i = G.raw.value (A.localJobs i)-(((A.cells i).card-1 : ℕ) : ℚ) := by
  rw [G.sum_profit (fun _ hj => (A.elig i hj).2)]
  unfold Partition.net Gap.count
  push_cast
  rfl

theorem net_sum : ∑ i, A.partition.net i =
    G.raw.value A.jobs - ((n : ℚ)-1-A.fixedBars.card) := by
  simp only [A.net_eq,sum_sub_distrib,A.internal_count]
  exact congrArg (fun x : ℚ => x-((n : ℚ)-1-A.fixedBars.card))
    (sum_fiberwise A.jobs A.owner G.profit)

def extra (j : Job n m P) : ℚ :=
  if j ∈ A.s ∧ useful j = false then G.profit j else 0

theorem split_profit : G.raw.value A.s = G.raw.value A.jobs + ∑ j, A.extra j := by
  change A.s.sum G.profit = A.jobs.sum G.profit + _
  rw [← sum_filter_add_sum_filter_not A.s (fun j => useful j = true) G.profit]
  unfold jobs extra
  rw [← sum_filter]
  congr 2
  ext j
  simp

theorem triple (i : Fin (n-1)) :
    A.extra (.bar i)+A.extra (.startGuard i)+A.extra (.endGuard i) ≤
      2 + if i ∈ A.fixedBars then 1 else 0 := by
  simp only [extra,useful,profit,A.fixed_iff,Fixed,and_true]
  split_ifs <;> norm_num; tauto

theorem extra_le : ∑ j, A.extra j ≤
    2*u*n+3+2*v*n + 2*((n : ℚ)-1)+A.fixedBars.card := by
  have he : (∑ i, A.extra (.bar i))+(∑ i, A.extra (.startGuard i))+
      (∑ i, A.extra (.endGuard i)) ≤ 2*((n : ℚ)-1)+A.fixedBars.card := by
    have hh := sum_le_sum (s := univ) (fun i _ => A.triple i)
    have h₁ : ((n-1 : ℕ) : ℚ) = n-1 := by rw [Nat.cast_sub G.positive,Nat.cast_one]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,h₁,sum_boole] at hh
    simp only [filter_mem_eq_inter,univ_inter] at hh
    linarith
  have hu (j : Job n m P) : A.extra j ≤ G.profit j := by
    unfold extra
    split
    · exact le_rfl
    · exact (G.profit_positive j).le
  have hz (j : Job n m P) (hj : useful j = true) : A.extra j = 0 := by simp [extra,hj]
  have h₁ := hu .upper
  have h₂ := hu .lower
  have h₃ := hu .upperComplement
  have h₄ := hu .lowerComplement
  simp only [profit] at h₁ h₂ h₃ h₄
  rw [sum_jobs]
  have hg (i : Fin n) := hz (.g i) rfl
  have hh (i : Fin n) := hz (.h i) rfl
  have ha (i : Fin n) := hz (.a i) rfl
  have hr (k : Fin m) (i : Fin 3) := hz (.reward k i) rfl
  have hearly (i : Fin P) := hz (.early i) rfl
  have hlate (i : Fin P) := hz (.late i) rfl
  simp only [hg,hh,ha,hr,hearly,hlate,sum_const_zero]
  linarith

theorem account : G.raw.value A.s ≤
    (∑ i, A.partition.net i)+3*((n : ℚ)-1)+2*u*n+3+2*v*n := by
  rw [A.net_sum]
  linarith [A.split_profit,A.extra_le]

end Positioned

variable {γ : Type} [DecidableEq γ] {batch : ℕ → γ} {n₀ : ℕ} {ξ : ℚ} (G : Gadget n m P)

theorem raw_soundness
    (h : Replication n₀ n G.D P ξ) (hξ : 0 ≤ ξ)
    (hc : Consecutive batch id)
    (hm : ∀ w, ((Icc 1 n).filter (fun i => batch i = w)).card ≤ n₀)
    (hno : NoPromise (Icc 1 n) batch G.cellRank ξ)
    {s : Finset (Job n m P)} (hs : G.raw.Feasible s) :
    G.raw.value s ≤ (b+f+2*ξ)*n := by
  obtain ⟨y,hy⟩ := hs
  by_cases hj : Job.upper ∈ s ∧ Job.lower ∈ s ∧ Job.upperComplement ∈ s ∧ Job.lowerComplement ∈ s
  · obtain ⟨hu,hl,huc,hlc⟩ := hj
    obtain ⟨z,hz⟩ := G.frame hy hu hl huc hlc
    let A : Positioned G := ⟨s,z,hu,hl,hz⟩
    exact A.partition.no_bound hc hm hno h.large h.selectors h.copies h.total A.account
  · exact (G.missing_end_bound hy hj).trans (mul_le_mul_of_nonneg_right (by linarith) h.total_pos.le)

/-- The upper bound on the profit of every feasible packing of the
integer instance on a No list. -/
theorem soundness
    (h : Replication n₀ n G.D P ξ) (hξ : 0 ≤ ξ)
    (hc : Consecutive batch id)
    (hm : ∀ w, ((Icc 1 n).filter (fun i => batch i = w)).card ≤ n₀)
    (hno : NoPromise (Icc 1 n) batch G.cellRank ξ)
    {s : Finset (Job n m P)} (hs : G.scaled.Feasible s) :
    G.scaled.value s ≤ (b+f+2*ξ)*n*profitScale := by
  rw [G.scaled_value,mul_comm]
  exact mul_le_mul_of_nonneg_right (G.raw_soundness h hξ hc hm hno ((G.scaled_feasible s).mp hs))
    (by positivity)

end SAP.Lower.Gadget
