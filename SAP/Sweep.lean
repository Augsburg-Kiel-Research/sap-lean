/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under the Apache 2.0 license as described in the file LICENSE.
Adapted from DSA/Sweep.lean. Added additive rewards and maximization
within each frontier class.
-/
module

public import SAP.Exact

@[expose] public section

/-! A choice may mean rejection. Equal frontier keys admit the same continuations.
The table keeps the most profitable witness for each key. -/
namespace SAP.Sweep
open DSA.Sweep

section Sorting
variable {α κ : Type} [DecidableEq κ] (code : α → κ) (val : α → ℚ)

def sort (xs : List α) := xs.mergeSort fun x y => decide (val x ≤ val y)

theorem ordered (xs : List α) :
    (sort val xs).Pairwise (fun i j => val i ≤ val j) := by
  have ht : ∀ i j k, decide (val i ≤ val j) = true → decide (val j ≤ val k) = true →
      decide (val i ≤ val k) = true := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ a b => a.trans b
  have hc : ∀ i j, (decide (val i ≤ val j) || decide (val j ≤ val i)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun i j => le_total _ _
  exact (List.pairwise_mergeSort ht hc xs).imp fun e => of_decide_eq_true e

theorem merge_max {xs : List α} {x : α}
    (ho : xs.Pairwise (fun i j => val i ≤ val j)) (hx : x ∈ xs) :
    ∃ y ∈ merge code xs, code y = code x ∧ val x ≤ val y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [merge]
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp hx with rfl | hx
    · split
      · obtain ⟨y,hy,he⟩ := List.mem_map.mp (by assumption : code x ∈ (merge code xs).map code)
        exact ⟨y,hy,he,hl y ((merge_sublist _ _).subset hy)⟩
      · exact ⟨x,List.mem_cons_self,rfl,le_rfl⟩
    · obtain ⟨y,hy,he⟩ := ih ht hx
      split
      · exact ⟨y,hy,he⟩
      · exact ⟨y,List.mem_cons_of_mem _ hy,he⟩

end Sorting

variable {ι : Type} [DecidableEq ι] (pay : ι → ℕ → ℚ)

def score (seen : List ι) (x : ι → ℕ) := (seen.map fun i => pay i (x i)).sum

theorem score_put {seen : List ι} {i : ι} (hi : i ∉ seen) (x : ι → ℕ) (v : ℕ) :
    score pay (i :: seen) (put x i v) = pay i v + score pay seen x := by
  simp only [score,List.map_cons,List.sum_cons,put,ite_true]
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [ite_eq_right (show j ≠ i by rintro rfl; contradiction)]

def dp (meet : ι → ι → Prop) [DecidableRel meet]
    (check : List ι → (ι → ℕ) → Bool) (cap : ℕ) :
    List ι → List ι → List (ι → ℕ)
  | [], _ => [fun _ => 0]
  | i :: seen, future =>
    let prev := dp meet check cap seen (i :: future)
    merge (key meet (i :: seen) future)
      (sort (score pay (i :: seen)) (steps check cap i seen prev))

variable {meet : ι → ι → Prop} [DecidableRel meet]
  {check : List ι → (ι → ℕ) → Bool} {cap : ℕ}
  {seen future : List ι} {x : ι → ℕ} {pay}

theorem sound (laws : LocalTest meet check cap)
    (hx : x ∈ dp pay meet check cap seen future) : check seen x = true := by
  cases seen with
  | nil =>
    simp [dp] at hx
    exact hx.symm ▸ laws.empty
  | cons i is =>
    rw [dp] at hx
    have hm := List.mem_mergeSort.mp ((merge_sublist _ _).subset hx)
    exact (mem_steps.mp hm).choose_spec.2.2

theorem complete (pay : ι → ℕ → ℚ) (laws : LocalTest meet check cap)
    (hn : seen.Nodup) (hx : check seen x = true) (future : List ι) :
    ∃ y ∈ dp pay meet check cap seen future, key meet seen future y = key meet seen future x ∧
      score pay seen x ≤ score pay seen y := by
  induction seen generalizing future with
  | nil => exact ⟨(fun _ => 0), by simp [dp], rfl, le_refl _⟩
  | cons i is ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨y, hy, he, hv⟩ := ih hn' (laws.drop hx) (i :: future)
    have agree := List.map_inj_left.mp he
    have hz : put y i (x i) ∈ steps check cap i is (dp pay meet check cap is (i :: future)) := by
      refine mem_steps.mpr ⟨y, hy, ⟨x i, laws.bounded hx (by simp), rfl⟩,
        laws.replace hi hx (sound laws hy) ?_⟩
      intro j hj hm
      exact agree j (mem_frontier.mpr ⟨hj, i, by simp, hm⟩)
    obtain ⟨z, hz', hze,hm⟩ := merge_max (key meet (i :: is) future) (score pay (i :: is))
      (ordered _ _) (List.mem_mergeSort.mpr hz)
    refine ⟨z, hz', hze.trans (List.map_congr_left ?_), le_trans ?_ hm⟩
    · intro j hj
      obtain ⟨hjs, k, hk, hmk⟩ := mem_frontier.mp hj
      by_cases h : j = i
      · simp [put, h]
      · have hjs' := (List.mem_cons.mp hjs).resolve_left h
        rw [put, ite_eq_right h]
        exact agree j (mem_frontier.mpr ⟨hjs', k, List.mem_cons_of_mem _ hk, hmk⟩)
    · rw [score_put pay hi]
      change (pay i (x i) + score pay is x) ≤ _
      exact add_le_add_right hv _

theorem distinct (pay : ι → ℕ → ℚ) (meet : ι → ι → Prop) [DecidableRel meet]
    (check : List ι → (ι → ℕ) → Bool) (cap : ℕ) (seen future : List ι) :
    ((dp pay meet check cap seen future).map (key meet seen future)).Nodup := by
  cases seen with
  | nil => simp [dp]
  | cons i is => exact merge_nodup _ _

end SAP.Sweep
