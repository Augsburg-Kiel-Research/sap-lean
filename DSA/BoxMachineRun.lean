/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineTick

@[expose] public section

/-!
# Simulation of all levels of one denominator

The remaining requests in the recursive definition are exactly the
subsequence at or below the current level. Thus rescanning the original
source at each tick agrees with the recursive filters, including ties.
-/

namespace DSA.Machine.Boxing.Layers
open DSA.Box DSA.Box.Algorithm

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {tag : ι ↪ ℕ} {p k n M : ℕ} {h : ℚ}
    {i : ι} {us xs ys : List ι} {v : Trays ι} {z : State}

theorem carryRun_spec (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) (hn : us.Nodup)
    (hw : ∀ j ∈ us, Match p h k (level h (X.height j)) (X.height j))
    (hs : (ys ++ xs).Perm us)
    (hd : M+n = depth X h us)
    (ha : xs = us.filter (fun j => decide (level h (X.height j) ≤ n)))
    (hg : Good X (width p h k n) ys v)
    (hm : Model X tag i (width p h k n) v us.length M z) :
    Model X tag i (2*width p h k 0) (carry X p h k n xs v) us.length (depth X h us + 1)
      (carryRun (problem X tag p h k i us) z n) := by
  induction n generalizing xs ys M v z with
  | zero =>
    simp only [Nat.add_zero] at hd
    subst M
    have hc : xs = us.filter (fun j => decide (level h (X.height j) = 0)) := by
      simpa only [Nat.le_zero] using ha
    have hw' (j : ι) (hj : j ∈ xs) : Match p h k 0 (X.height j) := by
      rw [hc] at hj
      obtain ⟨hj,he⟩ := List.mem_filter.mp hj
      rw [← of_decide_eq_true he]
      exact hw j hj
    have hs' : ((ys ++ xs) ++ []).Perm us := by simpa
    rw [carry,carryRun,List.range_one,List.reverse_singleton,List.foldl_cons,List.foldl_nil]
    exact (tick_spec (n := 0) (M := depth X h us) hp hh hk hk (by simp) hn hs' le_rfl hc hw' hg hm).2
  | succ n ih =>
    let q := fun j => decide (level h (X.height j) = n+1)
    let now := xs.filter q
    let later := xs.filter (fun j => !q j)
    have hc : now = us.filter (fun j => decide (level h (X.height j) = n+1)) := by
      unfold now
      rw [ha,List.filter_filter]
      apply List.filter_congr
      intro j _
      simp [q]
      exact Eq.le
    have hl : later = us.filter (fun j => decide (level h (X.height j) ≤ n)) := by
      unfold later
      rw [ha,List.filter_filter]
      apply List.filter_congr
      intro j _
      apply Bool.eq_iff_iff.mpr
      simp only [q,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      omega
    have hw' (j : ι) (hj : j ∈ now) : Match p h k (n+1) (X.height j) := by
      rw [hc] at hj
      obtain ⟨hj,he⟩ := List.mem_filter.mp hj
      rw [← of_decide_eq_true he]
      exact hw j hj
    have hs' : ((ys ++ now) ++ later).Perm us := by
      rw [List.append_assoc]
      exact ((List.filter_append_perm q xs).append_left _).trans hs
    obtain ⟨he,hz⟩ := tick_spec (n := n+1) (M := M) hp hh hk (show 0 < 2 by omega) (by simp) hn hs'
      (by omega) hc hw' hg hm
    rw [Nat.cast_ofNat,width_double] at he
    rw [width_double] at hz
    rw [carryRun,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.foldl_cons,carry]
    exact ih hs' (by omega) hl he hz

theorem run_spec (tag : ι ↪ ℕ) (i : ι) (hp : 0 < p) (hh : 0 < h) (hk : 0 < k)
    (hn : us.Nodup) (hx : ∀ j ∈ us, X.height j ≤ h)
    (hk' : ∀ j ∈ us, denominator p h (X.height j) = k) :
    Model X tag i (2*width p h k 0) (column X p h k us) us.length (depth X h us + 1)
      (run (problem X tag p h k i us)) := by
  have hw (j : ι) (hj : j ∈ us) : Match p h k (level h (X.height j)) (X.height j) := by
    rw [← hk' j hj]
    exact (round_spec hp (X.pos j) (hx j hj)).2.2
  have hg : Good X (width p h k (depth X h us)) [] (blank ι) := by
    constructor <;> simp [blank]
  have hm : Model X tag i (width p h k (depth X h us)) (blank ι) us.length 0 ([],[]) := by
    constructor <;> simp [blank,encode]
  have ha : us = us.filter (fun j => decide (level h (X.height j) ≤ depth X h us)) :=
    (List.filter_eq_self.mpr fun _ hj => decide_eq_true (level_le hj)).symm
  rw [run,problem_depth,Algorithm.column]
  exact carryRun_spec hp hh hk hn hw (by simp) (by simp) ha hg hm

end DSA.Machine.Boxing.Layers
