/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepOrder

@[expose] public section

/-!
# Sweep with shared cells, explicit reservations and overflow

Each request chooses one of the indices 0 to `cap`. The finite input
tables describe allowed choices, pairwise conflicts and consumption
of each shared budget. Loads use the entire nominal height at every
slot covered by the lifetime. All comparisons are rational.

Checking at the start times suffices. For arbitrary choices, at each
time the active set is a subset of the set active at its last arrival.
The algorithm keeps one full assignment per frontier restriction,
including the choices of requests that have already departed.
-/

namespace DSA.Sweep

variable {ι : Type} {m : ℕ}

/-- A finite family of simultaneous capacity tests. -/
structure Rules (ι : Type) (m : ℕ) where
  allowed : ι → ℕ → Bool
  compatible : ι → ℕ → ι → ℕ → Bool
  usage : ι → ℕ → Fin m → ℚ
  budget : Fin m → ℚ
  usage_nonneg : ∀ i c d, 0 ≤ usage i c d
  budget_nonneg : ∀ d, 0 ≤ budget d

namespace Rules

variable (R : Rules ι m) (cap : ℕ)

/-- All checks at a single slot. -/
def Safe (l : List ι) (x : ι → ℕ) : Prop :=
  (∀ i ∈ l, x i ≤ cap ∧ R.allowed i (x i) = true) ∧
  (∀ i ∈ l, ∀ j ∈ l, i ≠ j → R.compatible i (x i) j (x j) = true) ∧
  (∀ d : Fin m, (l.map fun i => R.usage i (x i) d).sum ≤ R.budget d)

instance [DecidableEq ι] (l : List ι) (x : ι → ℕ) : Decidable (R.Safe cap l x) := by
  unfold Safe
  infer_instance

theorem safe_nil (x : ι → ℕ) : R.Safe cap [] x := by
  simp [Safe, R.budget_nonneg]

variable {R cap} {l l' : List ι} {x y : ι → ℕ}

theorem Safe.sublist (h : R.Safe cap l x) (hs : l'.Sublist l) : R.Safe cap l' x := by
  refine ⟨fun i hi => h.1 i (hs.subset hi),
    fun i hi j hj => h.2.1 i (hs.subset hi) j (hs.subset hj), fun d => ?_⟩
  refine le_trans ((hs.map (fun i => R.usage i (x i) d)).sum_le_sum ?_) (h.2.2 d)
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  exact R.usage_nonneg _ _ _

theorem Safe.change (h : R.Safe cap l x) (he : ∀ i ∈ l, y i = x i) : R.Safe cap l y := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [he i hi]
    exact h.1 i hi
  · intro i hi j hj
    rw [he i hi, he j hj]
    exact h.2.1 i hi j hj
  · intro d
    have e : (l.map fun i => R.usage i (y i) d) = (l.map fun i => R.usage i (x i) d) :=
      List.map_congr_left fun i hi => by rw [he i hi]
    rw [e]
    exact h.2.2 d

theorem Safe.perm (h : R.Safe cap l x) (hp : l.Perm l') : R.Safe cap l' x := by
  refine ⟨fun i hi => h.1 i (hp.mem_iff.mpr hi),
    fun i hi j hj => h.2.1 i (hp.mem_iff.mpr hi) j (hp.mem_iff.mpr hj), ?_⟩
  intro d
  rw [← (hp.map (fun i => R.usage i (x i) d)).sum_eq]
  exact h.2.2 d

end Rules

variable (X : Instance ι)

/-- The active labels, in the order of the list. -/
def during (l : List ι) (t : ℚ) : List ι := l.filter fun i => decide (X.Active i t)

@[simp] theorem mem_during {l : List ι} {t : ℚ} {i : ι} :
    i ∈ during X l t ↔ i ∈ l ∧ X.Active i t := by simp [during]

private theorem older_subset (l : List ι) (t : ℚ) :
    during X l t = [] ∨ ∃ i ∈ l, (during X l t).Sublist (during X l (X.start i)) := by
  classical
  by_cases hn : during X l t = []
  · exact Or.inl hn
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (during X l t).toFinset X.start
    ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨hil, hait⟩ := (mem_during X).mp (List.mem_toFinset.mp hi)
  refine Or.inr ⟨i, hil, ?_⟩
  have he : during X (during X l t) (X.start i) = during X l t := by
    refine List.filter_eq_self.mpr fun j hj => decide_eq_true ?_
    exact ⟨hmax j (List.mem_toFinset.mpr hj), hait.1.trans_lt ((mem_during X).mp hj).2.2⟩
  have hs : (during X (during X l t) (X.start i)).Sublist (during X l (X.start i)) :=
    List.Sublist.filter _ List.filter_sublist
  rw [he] at hs
  exact hs

variable (R : Rules ι m) (cap : ℕ)

/-- A single assignment meeting the constraints throughout all lifetimes. -/
def Feasible (l : List ι) (x : ι → ℕ) : Prop := ∀ t, R.Safe cap (during X l t) x

variable [DecidableEq ι]

def checkStarts (l : List ι) (x : ι → ℕ) : Bool :=
  l.all fun i => decide (R.Safe cap (during X l (X.start i)) x)

theorem checkStarts_iff {l : List ι} {x : ι → ℕ} :
    checkStarts X R cap l x = true ↔ Feasible X R cap l x := by
  simp only [checkStarts, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h t => ?_, fun h i _ => h _⟩
  rcases older_subset X l t with he | ⟨i, hi, hs⟩
  · rw [he]
    exact R.safe_nil cap _
  · exact (h i hi).sublist hs

theorem starts_local : LocalTest (touches X.Meet) (checkStarts X R cap) cap where
  empty := by simp [checkStarts]
  drop := by
    intro i is x h
    refine (checkStarts_iff X R cap).mpr fun t =>
      ((checkStarts_iff X R cap).mp h t).sublist ?_
    exact List.Sublist.filter _ (List.sublist_cons_self _ _)
  bounded := by
    intro is x i h hi
    exact (((checkStarts_iff X R cap).mp h (X.start i)).1 i
      ((mem_during X).mpr ⟨hi, X.active_start i⟩)).1
  replace := by
    intro i is x y hn hx hy he
    refine (checkStarts_iff X R cap).mpr fun t => ?_
    by_cases hit : X.Active i t
    · refine ((checkStarts_iff X R cap).mp hx t).change ?_
      intro j hj
      obtain ⟨hj', hjt⟩ := (mem_during X).mp hj
      by_cases h : j = i
      · simp [put, h]
      rw [put, ite_eq_right h]
      exact he j ((List.mem_cons.mp hj').resolve_left h) (Or.inl (X.meet_of_active hjt hit))
    · have hskip : during X (i :: is) t = during X is t := by
        simp [during, hit]
      rw [hskip]
      refine ((checkStarts_iff X R cap).mp hy t).change ?_
      intro j hj
      have h : j ≠ i := fun e => hn (e ▸ ((mem_during X).mp hj).1)
      simp [put, h]

/-- Search over all placements for a fixed choice set and the given budgets. -/
def assign (ids : List ι) : Option (ι → ℕ) :=
  (table (touches X.Meet) (checkStarts X R cap) cap (X.arrivals ids).reverse []).head?

omit [DecidableEq ι] in
theorem feasible_perm {ids ids' : List ι} {x : ι → ℕ} (h : Feasible X R cap ids x)
    (hp : ids.Perm ids') : Feasible X R cap ids' x :=
  fun t => (h t).perm (hp.filter _)

theorem assign_sound {ids : List ι} {x : ι → ℕ} (hs : assign X R cap ids = some x) :
    Feasible X R cap ids x := by
  have hx : x ∈ table (touches X.Meet) (checkStarts X R cap) cap (X.arrivals ids).reverse [] :=
    List.mem_of_mem_head? hs
  have hf := (checkStarts_iff X R cap).mp (table_sound (starts_local X R cap) hx)
  exact feasible_perm X R cap hf ((List.reverse_perm _).trans (X.arrivals_perm ids))

theorem assign_complete {ids : List ι} {x : ι → ℕ} (hn : ids.Nodup)
    (hx : Feasible X R cap ids x) :
    ∃ y, assign X R cap ids = some y := by
  have hr := List.nodup_reverse.mpr (X.arrivals_nodup hn)
  have hp := (List.reverse_perm _).trans (X.arrivals_perm ids)
  have hc := (checkStarts_iff X R cap).mpr (feasible_perm X R cap hx hp.symm)
  obtain ⟨y, hy, _⟩ := table_complete (starts_local X R cap) hr hc []
  unfold assign
  cases ht : table (touches X.Meet) (checkStarts X R cap) cap (X.arrivals ids).reverse [] with
  | nil => simp [ht] at hy
  | cons a l => exact ⟨a, rfl⟩

theorem assign_trials_le [Fintype ι] {ids : List ι} {K : ℕ} (hn : ids.Nodup)
    (hk : ∀ t, (X.live t).card ≤ K) :
    X.trials (checkStarts X R cap) cap (X.arrivals ids).reverse [] ≤ ids.length * (cap+1)^K := by
  have ht := X.trials_le (starts_local X R cap) hn
    (seen := (X.arrivals ids).reverse) (future := []) (by simp) hk
  simpa [(X.arrivals_perm ids).length_eq] using ht

/-- For an enumeration of all labels, this is the usual geometric and
load specification, with a choice fixed over the whole lifetime. -/
theorem feasible_iff [Fintype ι] {ids : List ι} {x : ι → ℕ}
    (hn : ids.Nodup) (hall : ∀ i, i ∈ ids) :
    Feasible X R cap ids x ↔
      (∀ i, x i ≤ cap ∧ R.allowed i (x i) = true) ∧
      (∀ i j, i ≠ j → X.Meet i j → R.compatible i (x i) j (x j) = true) ∧
      (∀ t d, ∑ i ∈ X.live t, R.usage i (x i) d ≤ R.budget d) := by
  have he (t : ℚ) (d : Fin m) :
      ∑ i ∈ X.live t, R.usage i (x i) d = ((during X ids t).map fun i => R.usage i (x i) d).sum := by
    have hl : X.live t = (during X ids t).toFinset := by
      ext i
      simp [hall i]
    rw [hl]
    exact List.sum_toFinset _ (List.Nodup.filter _ hn)
  constructor
  · intro h
    refine ⟨fun i => (h (X.start i)).1 i
      ((mem_during X).mpr ⟨hall i, X.active_start i⟩), ?_, ?_⟩
    · intro i j hij hm
      obtain ⟨t, hi, hj⟩ := X.meet_iff.mp hm
      exact (h t).2.1 i ((mem_during X).mpr ⟨hall i, hi⟩) j
        ((mem_during X).mpr ⟨hall j, hj⟩) hij
    · intro t d
      rw [he t d]
      exact (h t).2.2 d
  · rintro ⟨ha, hp, hb⟩ t
    refine ⟨fun i _ => ha i, ?_, ?_⟩
    · intro i hi j hj hij
      exact hp i j hij (X.meet_of_active ((mem_during X).mp hi).2 ((mem_during X).mp hj).2)
    · intro d
      rw [← he t d]
      exact hb t d

end DSA.Sweep
