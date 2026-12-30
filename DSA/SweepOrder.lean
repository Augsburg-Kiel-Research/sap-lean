/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import DSA.Sweep

@[expose] public section

/-!
# Frontier size in arrival order

Process labels in nondecreasing start time. All requests in the frontier,
together with the next arrival, are active at its start time. This gives
a bound for the tables and the number of placement trials, including for
equal start times and departures coinciding with arrivals.
-/

namespace DSA.Instance

open DSA.Sweep

variable {ι : Type} (X : Instance ι)

/-- Sort the given list, retaining the original order at ties. -/
def arrivals (ids : List ι) : List ι :=
  ids.mergeSort (fun i j => decide (X.start i ≤ X.start j))

theorem arrivals_perm (ids : List ι) : (X.arrivals ids).Perm ids := List.mergeSort_perm _ _

theorem arrivals_nodup {ids : List ι} (hn : ids.Nodup) : (X.arrivals ids).Nodup :=
  (X.arrivals_perm ids).nodup_iff.mpr hn

@[simp] theorem mem_arrivals {ids : List ι} {i : ι} : i ∈ X.arrivals ids ↔ i ∈ ids :=
  List.mem_mergeSort

theorem arrivals_sorted (ids : List ι) :
    (X.arrivals ids).Pairwise (fun i j => X.start i ≤ X.start j) := by
  let le := fun i j => decide (X.start i ≤ X.start j)
  have ht : ∀ i j k, le i j = true → le j k = true → le i k = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ a b => a.trans b
  have hc : ∀ i j, (le i j || le j i) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun i j => le_total _ _
  exact (List.pairwise_mergeSort ht hc ids).imp fun e => of_decide_eq_true e

variable [Fintype ι] {ids seen future : List ι} {a : ι} {K : ℕ}

omit [Fintype ι] in
theorem active_frontier (hs : X.arrivals ids = seen.reverse ++ a :: future)
    {i : ι} (hi : i ∈ frontier (touches X.Meet) seen (a :: future)) :
    X.Active i (X.start a) := by
  obtain ⟨hi', j, hj, hm⟩ := mem_frontier.mp hi
  have h := X.arrivals_sorted ids
  rw [hs] at h
  obtain ⟨_, hfuture, hcut⟩ := List.pairwise_append.mp h
  refine ⟨hcut i (List.mem_reverse.mpr hi') a (by simp), ?_⟩
  have haj : X.start a ≤ X.start j := by
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact le_rfl
    · exact (List.pairwise_cons.mp hfuture).1 j hj'
  exact haj.trans_lt (hm.elim (fun h => h.2) (fun h => h.1))

theorem frontier_succ_le (hn : ids.Nodup) (hs : X.arrivals ids = seen.reverse ++ a :: future)
    (hk : ∀ t, (X.live t).card ≤ K) :
    (frontier (touches X.Meet) seen (a :: future)).length + 1 ≤ K := by
  classical
  have h := X.arrivals_nodup hn
  rw [hs] at h
  obtain ⟨hseen, _, hd⟩ := List.nodup_append.mp h
  have hnodup : (a :: frontier (touches X.Meet) seen (a :: future)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, List.Nodup.filter _ (List.nodup_reverse.mp hseen)⟩
    exact hd a (List.mem_reverse.mpr (mem_frontier.mp hmem).1) a (by simp) rfl
  rw [← List.length_cons (a := a), ← List.toFinset_card_of_nodup hnodup]
  refine le_trans (Finset.card_le_card ?_) (hk (X.start a))
  intro i hi
  refine X.mem_live.mpr ?_
  rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl | hi'
  · exact X.active_start _
  · exact X.active_frontier hs hi'

theorem frontier_le (hn : ids.Nodup) (hs : X.arrivals ids = seen.reverse ++ future)
    (hk : ∀ t, (X.live t).card ≤ K) :
    (frontier (touches X.Meet) seen future).length ≤ K := by
  cases future with
  | nil => simp [frontier]
  | cons a future => exact Nat.le_of_succ_le (X.frontier_succ_le hn hs hk)

variable [DecidableEq ι]

theorem sweep_table_le {test : List ι → (ι → ℕ) → Bool} {cap : ℕ}
    (laws : LocalTest (touches X.Meet) test cap)
    (hn : ids.Nodup) (hs : X.arrivals ids = seen.reverse ++ future)
    (hk : ∀ t, (X.live t).card ≤ K) :
    (table (touches X.Meet) test cap seen future).length ≤ (cap+1)^K :=
  (table_size laws seen future).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (X.frontier_le hn hs hk))

/-- Number of calls of the feasibility test during one run of `table`.
The factor `cap + 1` counts all values in `List.range (cap+1)`, including
those immediately rejected by the filter. -/
def trials (test : List ι → (ι → ℕ) → Bool) (cap : ℕ) : List ι → List ι → ℕ
  | [], _ => 0
  | a :: seen, future =>
    trials test cap seen (a :: future) +
    (table (touches X.Meet) test cap seen (a :: future)).length * (cap+1)

theorem trials_step_le {test : List ι → (ι → ℕ) → Bool} {cap : ℕ}
    (laws : LocalTest (touches X.Meet) test cap)
    (hn : ids.Nodup) (hs : X.arrivals ids = seen.reverse ++ a :: future)
    (hk : ∀ t, (X.live t).card ≤ K) :
    (table (touches X.Meet) test cap seen (a :: future)).length * (cap+1) ≤ (cap+1)^K := by
  refine (Nat.mul_le_mul_right _ (table_size laws seen (a :: future))).trans ?_
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (X.frontier_succ_le hn hs hk)

theorem trials_le {test : List ι → (ι → ℕ) → Bool} {cap : ℕ}
    (laws : LocalTest (touches X.Meet) test cap)
    (hn : ids.Nodup) (hs : X.arrivals ids = seen.reverse ++ future)
    (hk : ∀ t, (X.live t).card ≤ K) :
    X.trials test cap seen future ≤ seen.length * (cap+1)^K := by
  induction seen generalizing future with
  | nil => simp [trials]
  | cons a seen ih =>
    have hs' : X.arrivals ids = seen.reverse ++ a :: future := by simpa using hs
    rw [trials, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add (ih hs') (X.trials_step_le laws hn hs' hk)

/-- Sum over all capacities, even those skipped after an earlier success. -/
def allTrials (h : ι → ℕ) (upper : ℕ) (ids : List ι) : ℕ :=
  ((List.range (upper+1)).map fun H =>
    X.trials (fits X.Meet h H) H (X.arrivals ids).reverse []).sum

theorem allTrials_le (h : ι → ℕ) (upper : ℕ) (hn : ids.Nodup)
    (hk : ∀ t, (X.live t).card ≤ K) :
    X.allTrials h upper ids ≤ (upper+1) * (ids.length * (upper+1)^K) := by
  have aux (l : List ℕ) (hl : ∀ H ∈ l, H ≤ upper) :
      (l.map fun H => X.trials (fits X.Meet h H) H (X.arrivals ids).reverse []).sum ≤
        l.length * (ids.length * (upper+1)^K) := by
    induction l with
    | nil => simp
    | cons H l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine Nat.add_le_add (ih fun i hi => hl i (List.mem_cons_of_mem _ hi)) ?_
      have ht := X.trials_le (fits_local X.Meet h H) hn
        (seen := (X.arrivals ids).reverse) (future := []) (by simp) hk
      rw [List.length_reverse, (X.arrivals_perm ids).length_eq] at ht
      exact ht.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.succ_le_succ (hl _ (by simp))) K))
  simpa [allTrials] using aux (List.range (upper+1)) (fun H hH =>
    Nat.lt_succ_iff.mp (List.mem_range.mp hH))

end DSA.Instance
