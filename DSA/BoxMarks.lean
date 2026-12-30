/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxCohort
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Balanced cohorts for marked slots

Processing a median mark removes every request meeting it. On either side of
the mark the remaining jobs are independent. At any time the residual load
is therefore bounded by one cohort per level, even when the number of marks
is much larger than the depth.
-/

namespace DSA.Box

variable {ι : Type} (X : Instance ι)

def Cohort.join (u v : Cohort ι) : Cohort ι :=
  ⟨u.residual ++ v.residual, u.ordinary ++ v.ordinary⟩

/-- All labels are accounted for. The load bound includes the active residual
jobs at unit height, independently of how those jobs will be colored later. -/
structure Correct (b s : ℕ) (xs : List ι) (g : Cohort ι) : Prop where
  perm : (g.residual ++ g.ordinary.flatten).Perm xs
  sized : Sized b g.ordinary
  load : ∀ t, s * (committed X b t g.ordinary + units (active X t) g.residual) ≤
    (s+2) * units (active X t) xs

def Peak (k : ℕ) (xs : List ι) : Prop := ∀ t, units (active X t) xs ≤ k

def Hit (marks : List ℚ) (xs : List ι) : Prop :=
  ∀ i ∈ xs, ∃ t ∈ marks, X.Active i t

variable {X} {b s k : ℕ} {u v : Cohort ι} {xs ys zs : List ι}

theorem Correct.join (hu : Correct X b s xs u) (hv : Correct X b s ys v)
    (hp : (xs ++ ys).Perm zs) : Correct X b s zs (u.join v) := by
  constructor
  · apply List.Perm.trans _ ((hu.perm.append hv.perm).trans hp)
    simp only [Cohort.join, List.flatten_append, List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _
  · intro l hl
    exact (List.mem_append.mp hl).elim (hu.sized l) (hv.sized l)
  · intro t
    have hc : committed X b t (u.join v).ordinary =
        committed X b t u.ordinary + committed X b t v.ordinary := by
      rw [committed, Cohort.join, units_append, Nat.mul_add]
      rfl
    rw [hc, ← units_perm _ hp, units_append]
    change s * (_ + units _ (u.residual ++ v.residual)) ≤ _
    rw [units_append]
    have h₁ := hu.load t
    have h₂ := hv.load t
    simp only [Nat.mul_add] at h₁ h₂ ⊢
    omega

theorem Correct.residual_mem (hu : Correct X b s xs u) {i : ι} (hi : i ∈ u.residual) :
    i ∈ xs := hu.perm.mem_iff.mp (List.mem_append_left _ hi)

theorem Correct.ordinary_mem (hu : Correct X b s xs u) {l : List ι}
    (hl : l ∈ u.ordinary) {i : ι} (hi : i ∈ l) : i ∈ xs :=
  hu.perm.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨l,hl,hi⟩))

theorem Peak.separated {m : ℚ} (hl : ∀ i ∈ xs, X.stop i ≤ m)
    (hr : ∀ i ∈ ys, m ≤ X.start i) (hx : Peak X k xs) (hy : Peak X k ys) :
    Peak X k (xs ++ ys) := by
  intro t
  rw [units_append]
  rcases lt_or_ge t m with ht | ht
  · have hz : units (active X t) ys = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      obtain ⟨i,hi,ha⟩ := units_pos.mp hp
      have ha' : X.Active i t := of_decide_eq_true ha
      exact ht.not_ge ((hr i hi).trans ha'.1)
    rw [hz, Nat.add_zero]
    exact hx t
  · have hz : units (active X t) xs = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      obtain ⟨i,hi,ha⟩ := units_pos.mp hp
      have ha' : X.Active i t := of_decide_eq_true ha
      exact ha'.2.not_ge ((hl i hi).trans ht)
    rw [hz, Nat.zero_add]
    exact hy t

theorem cohort_correct (hb : 0 < b) (hs : 0 < s) {m : ℚ}
    (hm : ∀ i ∈ xs, X.Active i m) : Correct X b s xs (cohort X b s xs) :=
  ⟨group_perm hb hs _ _ _, group_sized hb _ _ _ _, cohort_rows X hb hs hm⟩

def before (X : Instance ι) (m : ℚ) (i : ι) : Bool := decide (X.stop i ≤ m)

/-- The lists of marks used below are sorted in increasing order. -/
def balanced (X : Instance ι) (b s : ℕ) : ℕ → List ℚ → List ι → Cohort ι
  | 0, _, _ => ⟨[],[]⟩
  | n+1, ms, jobs =>
    match ms.drop (ms.length / 2) with
    | [] => ⟨[],[]⟩
    | m :: rs =>
      let remaining := jobs.filter (fun i => !(active X m i))
      let lower := balanced X b s n (ms.take (ms.length / 2)) (remaining.filter (before X m))
      let upper := balanced X b s n rs (remaining.filter (fun i => !(before X m i)))
      (cohort X b s (jobs.filter (active X m))).join (lower.join upper)

theorem Hit.empty (hx : Hit X [] xs) : xs = [] := by
  by_contra h
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs h
  obtain ⟨t,ht,_⟩ := hx i hi
  simp at ht

theorem balanced_correct (hb : 0 < b) (hs : 0 < s) (n : ℕ) {ms : List ℚ}
    (ho : ms.Pairwise (· ≤ ·)) (hlen : ms.length < 2 ^ n) (hx : Hit X ms xs) :
    Correct X b s xs (balanced X b s n ms xs) ∧
    Peak X (2 * (b*s*s) * n) (balanced X b s n ms xs).residual := by
  induction n generalizing xs ms with
  | zero =>
    have h : ms = [] := by simpa using hlen
    subst ms
    rw [hx.empty]
    simp [balanced, Peak]
    exact ⟨by simp, by simp [Sized], by simp [committed]⟩
  | succ n ih =>
    rw [balanced]
    cases hd : ms.drop (ms.length / 2) with
    | nil =>
      have h := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at h
      have he : ms = [] := List.length_eq_zero_iff.mp (by omega)
      subst ms
      rw [hx.empty]
      simp [Peak]
      exact ⟨by simp, by simp [Sized], by simp [committed]⟩
    | cons m rs =>
      let ls := ms.take (ms.length / 2)
      have hm : ls ++ m :: rs = ms := by
        dsimp only [ls]
        rw [← hd, List.take_append_drop]
      have hsort : (ls ++ m :: rs).Pairwise (· ≤ ·) := hm.symm ▸ ho
      obtain ⟨hls,hrs,hsep⟩ := List.pairwise_append.mp hsort
      obtain ⟨hmr,hr⟩ := List.pairwise_cons.mp hrs
      have hlm : ∀ t ∈ ls, t ≤ m := fun t ht => hsep t ht m (by simp)
      have hlen₁ : ls.length = ms.length / 2 := by simp [ls]; omega
      have hlen₂ := congrArg List.length hm
      simp only [List.length_append, List.length_cons] at hlen₂
      rw [Nat.pow_succ] at hlen
      let mid := xs.filter (active X m)
      let other := xs.filter (fun i => !(active X m i))
      let lo := other.filter (before X m)
      let hi := other.filter (fun i => !(before X m i))
      have hc : ∀ i ∈ mid, X.Active i m :=
        fun i h => of_decide_eq_true (List.mem_filter.mp h).2
      have hleft : ∀ i ∈ lo, X.stop i ≤ m :=
        fun i h => of_decide_eq_true (List.mem_filter.mp h).2
      have hright : ∀ i ∈ hi, m < X.start i := by
        intro i h
        simp only [hi, other, List.mem_filter, Bool.not_eq_true', before,
          active, decide_eq_false_iff_not] at h
        exact lt_of_not_ge fun hsm => h.1.2 ⟨hsm,lt_of_not_ge h.2⟩
      have hxlo : Hit X ls lo := by
        intro i h
        obtain ⟨t,ht,ha⟩ := hx i (List.mem_filter.mp (List.mem_filter.mp h).1).1
        rw [← hm, List.mem_append, List.mem_cons] at ht
        rcases ht with ht | rfl | ht
        · exact ⟨t,ht,ha⟩
        · exact False.elim (ha.2.not_ge (hleft i h))
        · exact False.elim (ha.2.not_ge ((hleft i h).trans (hmr t ht)))
      have hxhi : Hit X rs hi := by
        intro i h
        obtain ⟨t,ht,ha⟩ := hx i (List.mem_filter.mp (List.mem_filter.mp h).1).1
        rw [← hm, List.mem_append, List.mem_cons] at ht
        rcases ht with ht | rfl | ht
        · exact False.elim ((hright i h).not_ge (ha.1.trans (hlm t ht)))
        · exact False.elim ((hright i h).not_ge ha.1)
        · exact ⟨t,ht,ha⟩
      obtain ⟨cl,pl⟩ := ih hls (by omega) hxlo
      obtain ⟨cr,pr⟩ := ih hr (by omega) hxhi
      have cc := cohort_correct hb hs hc
      have cp : Correct X b s other _ := cl.join cr (List.filter_append_perm _ _)
      constructor
      · exact cc.join cp (List.filter_append_perm _ _)
      · have pp := Peak.separated (m := m)
          (fun i h => hleft i (cl.residual_mem h))
          (fun i h => (hright i (cr.residual_mem h)).le) pl pr
        intro t
        have hmid : units (active X t) (cohort X b s mid).residual ≤ 2 * (b*s*s) :=
          (List.length_filter_le _ _).trans (group_residual b s _ _ _)
        simp only [Cohort.join, units_append, Nat.mul_succ]
        specialize pp t
        rw [units_append] at pp
        exact (Nat.add_le_add hmid pp).trans_eq (Nat.add_comm _ _)


/-- The levels needed when the two endpoints of every changing residual
request are marked. The parameter m is b s². -/
def levels (m : ℕ) := 8 + (m.log2 + 1) * 2

def budget (m : ℕ) := 2*m*levels m

theorem budget_le {m : ℕ} (hm : 0 < m) : budget m ≤ 24*m*m := by
  have h : levels m ≤ 12*m := by
    unfold levels
    have := Nat.log2_le_self m
    omega
  unfold budget
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

theorem marks_fit {m : ℕ} (hm : 0 < m) : 1 + 4*budget m < 2 ^ levels m := by
  have hp := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := m))) 2
  have hp' : 1 ≤ m*m := Nat.mul_pos hm hm
  have hb := budget_le hm
  rw [levels, Nat.pow_add, Nat.pow_mul]
  have h₁ : 1 + 4*budget m < 2^8 * m^2 := by
    rw [sq]
    rw [Nat.mul_assoc] at hb
    omega
  exact h₁.trans_le (Nat.mul_le_mul_left _ hp)

end DSA.Box
