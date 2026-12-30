/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Exact

@[expose] public section

/-!
# Local ratio for a list of placements at a common cut

Each candidate occupies a half-open interval of addresses. Two candidates
conflict if their intervals intersect or if they represent the same task.
The pivot has the earliest right endpoint. Its closed neighborhood can
contain at most two members of an independent set, one on account of
overlap and one on account of the task name.
-/
namespace SAP.Quantitative.LocalRatio

open Finset

variable {ι τ : Type} [DecidableEq τ]

structure Candidates (ι τ : Type) where
  task : ι → τ
  lo : ι → ℚ
  hi : ι → ℚ

namespace Candidates

variable (C : Candidates ι τ)

def Cross (i j : ι) := C.lo i < C.hi j ∧ C.lo j < C.hi i

def Conflict (i j : ι) := C.task i = C.task j ∨ C.Cross i j

instance (i j : ι) : Decidable (C.Cross i j) := by unfold Cross; infer_instance

instance (i j : ι) : Decidable (C.Conflict i j) := by unfold Conflict; infer_instance

def Independent (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ C.Conflict i j

omit [DecidableEq τ] in
theorem symm {i j : ι} : C.Conflict i j → C.Conflict j i :=
  fun h => h.imp Eq.symm And.symm

omit [DecidableEq τ] in
theorem self (i : ι) : C.Conflict i i := Or.inl rfl

variable {C}

omit [DecidableEq τ] in
theorem Independent.mono {s t : Finset ι} (h : C.Independent s) (ht : t ⊆ s) :
    C.Independent t := fun i hi j hj => h i (ht hi) j (ht hj)

omit [DecidableEq τ] in
theorem Independent.names {s : Finset ι} (h : C.Independent s) : Set.InjOn C.task s := by
  intro i hi j hj he
  exact by_contra (fun hn => h i hi j hj hn (Or.inl he))

variable [LinearOrder ι]

theorem Independent.card_neighbors {s : Finset ι} (h : C.Independent s)
    (a : ι) (ha : ∀ i ∈ s, C.hi a ≤ C.hi i) :
    (s.filter (C.Conflict a)).card ≤ 2 := by
  let names := s.filter (fun i => C.task a = C.task i)
  let cross := s.filter (C.Cross a)
  have hn : names.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact h.names hi hj (he.symm.trans hf)
  have hc : cross.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    by_contra ne
    exact h i hi j hj ne (Or.inr ⟨he.2.trans_le (ha j hj),hf.2.trans_le (ha i hi)⟩)
  have sub : s.filter (C.Conflict a) ⊆ names ∪ cross := by
    intro i hi
    obtain ⟨hi,he|he⟩ := mem_filter.mp hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,he⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hn hc))

variable (C)

def ties (s : Finset ι) (h : s.Nonempty) : Finset ι :=
  s.filter (fun i => C.hi i = (s.image C.hi).min' (h.image C.hi))

omit [DecidableEq τ] [LinearOrder ι] in
theorem ties_nonempty (s : Finset ι) (h : s.Nonempty) : (C.ties s h).Nonempty := by
  obtain ⟨i,hi,he⟩ := mem_image.mp ((s.image C.hi).min'_mem (h.image C.hi))
  exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

def pivot (s : Finset ι) (h : s.Nonempty) : ι := (C.ties s h).min' (C.ties_nonempty s h)

omit [DecidableEq τ] in
theorem pivot_spec (s : Finset ι) (h : s.Nonempty) :
    C.pivot s h ∈ s ∧ ∀ i ∈ s, C.hi (C.pivot s h) ≤ C.hi i := by
  obtain ⟨hp,he⟩ := mem_filter.mp ((C.ties s h).min'_mem (C.ties_nonempty s h))
  refine ⟨hp,fun i hi => ?_⟩
  rw [pivot,he]
  exact min'_le _ _ (mem_image_of_mem C.hi hi)

variable (a : ι) (w : ι → ℚ)

def charge (i : ι) : ℚ := if C.Conflict a i then w a else 0

def residual (i : ι) : ℚ := w i - C.charge a w i

omit [LinearOrder ι] in
theorem balance (s : Finset ι) :
    (∑ i ∈ s, w i) = (∑ i ∈ s, C.residual a w i) + ∑ i ∈ s, C.charge a w i := by
  unfold residual
  rw [sum_sub_distrib, sub_add_cancel]

theorem charge_bound {t : Finset ι} (hf : C.Independent t)
    (ha : ∀ i ∈ t, C.hi a ≤ C.hi i) (hw : 0 ≤ w a) :
    (∑ i ∈ t, C.charge a w i) ≤ 2 * w a := by
  have hc : ((t.filter (C.Conflict a)).card : ℚ) ≤ 2 := by
    exact_mod_cast hf.card_neighbors a ha
  unfold charge
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hw

def positive (s : Finset ι) : Finset ι := s.filter (fun i => 0 < C.residual a w i)

omit [LinearOrder ι] in
theorem positive_subset (s : Finset ι) : C.positive a w s ⊆ s := filter_subset _ _

omit [LinearOrder ι] in
theorem pivot_absent (s : Finset ι) : a ∉ C.positive a w s := by
  simp [positive,residual,charge,C.self]

omit [LinearOrder ι] in
theorem smaller {s : Finset ι} (ha : a ∈ s) : (C.positive a w s).card < s.card :=
  card_lt_card ((ssubset_iff_of_subset (C.positive_subset a w s)).mpr
    ⟨a,ha,C.pivot_absent a w s⟩)

omit [LinearOrder ι] in
theorem prune (s : Finset ι) :
    (∑ i ∈ s, C.residual a w i) ≤ ∑ i ∈ C.positive a w s, C.residual a w i :=
  sum_le_sum_of_subset_of_nonpos (C.positive_subset a w s) fun _ hi hn =>
    le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))

def restore (t : Finset ι) : Finset ι :=
  if ∀ i ∈ t, ¬ C.Conflict a i then insert a t else t

theorem restore_spec {s t : Finset ι} (hs : a ∈ s) (ht : t ⊆ C.positive a w s)
    (hf : C.Independent t) (ha : 0 ≤ w a) :
    C.restore a t ⊆ s ∧ C.Independent (C.restore a t) ∧
    (∑ i ∈ t, C.residual a w i) + w a ≤ ∑ i ∈ C.restore a t, w i := by
  have sub := ht.trans (C.positive_subset a w s)
  have hnot : a ∉ t := fun h => C.pivot_absent a w s (ht h)
  have hnonneg : ∀ i ∈ t, 0 ≤ C.charge a w i :=
    fun i _ => by unfold charge; split <;> first | exact ha | exact le_rfl
  unfold restore
  split
  next h =>
    refine ⟨insert_subset_iff.mpr ⟨hs,sub⟩,?_,?_⟩
    · intro i hi j hj hn
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
      · exact (hn rfl).elim
      · exact h j hj'
      · exact fun he => h i hi' (C.symm he)
      · exact hf i hi' j hj' hn
    · rw [sum_insert hnot]
      linarith only [C.balance a w t,sum_nonneg hnonneg]
  next h =>
    refine ⟨sub,hf,?_⟩
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    have hu := single_le_sum hnonneg hi
    rw [show C.charge a w i = w a from ite_eq_left he] at hu
    linarith only [C.balance a w t,hu]

/-- Pass the pivot charge by value so evaluating a residual weight makes
only one recursive call to the previous weight function. -/
@[noinline] def discount (amount : ℚ) (i : ι) : ℚ :=
  w i - if C.Conflict a i then amount else 0

def run : ℕ → Finset ι → (ι → ℚ) → Finset ι
  | 0, _, _ => ∅
  | n+1, s, w =>
    if h : s.Nonempty then
      let i := C.pivot s h
      C.restore i (run n (C.positive i w s) (C.discount i w (w i)))
    else ∅

theorem run_spec {n : ℕ} {s : Finset ι} {w : ι → ℚ} (hn : s.card ≤ n)
    (hw : ∀ i ∈ s, 0 ≤ w i) : C.run n s w ⊆ s ∧ C.Independent (C.run n s w) ∧
    ∀ t ⊆ s, C.Independent t → (∑ i ∈ t, w i) ≤ 2 * ∑ i ∈ C.run n s w, w i := by
  induction n generalizing s w with
  | zero =>
    have : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst s
    simp [run,Independent]
  | succ n ih =>
    rw [run]
    split
    next h =>
      let a := C.pivot s h
      obtain ⟨ha,hmin⟩ := C.pivot_spec s h
      have hn' := Nat.le_of_lt_succ ((C.smaller a w ha).trans_le hn)
      obtain ⟨sub,ind,good⟩ := ih hn' (w := C.residual a w) (fun _ hi => (mem_filter.mp hi).2.le)
      obtain ⟨sub',ind',gain⟩ := C.restore_spec a w ha sub ind (hw a ha)
      refine ⟨sub',ind',?_⟩
      intro t ht hf
      have cp := C.charge_bound a w hf (fun i hi => hmin i (ht hi)) (hw a ha)
      have recov := good (C.positive a w t) (filter_subset_filter _ ht)
        (hf.mono (C.positive_subset a w t))
      change _ ≤ 2 * ∑ i ∈ C.restore a (C.run n (C.positive a w s) (C.residual a w)), w i
      linarith only [cp,recov,gain,C.balance a w t,C.prune a w t]
    next h =>
      have : s = ∅ := not_nonempty_iff_eq_empty.mp h
      subst s
      simp [Independent]

end Candidates

/- The identifiers of candidates are ordered only to make the tie breaking
deterministic. A task may have several candidate placements. -/
variable [LinearOrder ι] (X : Instance τ) (task : ι → τ) (bottom : ι → ℚ)

def lists : Candidates ι τ := ⟨task,bottom,fun i => bottom i + X.height (task i)⟩

def selected (s : Finset ι) : Finset ι :=
  (lists X task bottom).run s.card s (fun i => X.profit (task i))

def address (t : Finset ι) (j : τ) : ℚ :=
  let ids := t.filter (fun i => task i = j)
  if h : ids.Nonempty then bottom (ids.min' h) else 0

def output (t : Finset ι) : Answer τ := ⟨t.image task,address task bottom t⟩

def solve (s : Finset ι) : Answer τ := output task bottom (selected X task bottom s)

variable {X task bottom} {s t : Finset ι}

theorem address_eq (h : (lists X task bottom).Independent t) {i : ι} (hi : i ∈ t) :
    address task bottom t (task i) = bottom i := by
  let ids := t.filter (fun j => task j = task i)
  have he : ids.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hm := mem_filter.mp (ids.min'_mem he)
  have eq : ids.min' he = i := h.names hm.1 hi hm.2
  change (if h : ids.Nonempty then bottom (ids.min' h) else 0) = bottom i
  rw [dite_eq_left he,eq]

omit [LinearOrder ι] in
theorem profit_eq (h : (lists X task bottom).Independent t) :
    X.value (t.image task) = ∑ i ∈ t, X.profit (task i) :=
  sum_image h.names

theorem output_valid (h : (lists X task bottom).Independent t)
    (bounds : ∀ i ∈ t, 0 ≤ bottom i ∧ bottom i + X.height (task i) ≤ X.capacity) :
    X.Valid (output task bottom t) := by
  unfold Instance.Valid output
  dsimp only
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [address_eq h hi]
    exact Rat.cast_nonneg.mpr (bounds i hi).1
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [address_eq h hi,← Rat.cast_add]
    exact Rat.cast_le.mpr (bounds i hi).2
  · intro j hj k hk ne _
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    have hc := h a ha b hb (fun e => ne (congrArg task e))
    rw [address_eq h ha,address_eq h hb,← Rat.cast_add,← Rat.cast_add]
    by_cases hn : bottom a + X.height (task a) ≤ bottom b
    · exact Or.inl (Rat.cast_le.mpr hn)
    · exact Or.inr (Rat.cast_le.mpr (le_of_not_gt fun hh =>
        hc (Or.inr ⟨hh,lt_of_not_ge hn⟩)))

theorem solve_spec
    (bounds : ∀ i ∈ s, 0 ≤ bottom i ∧ bottom i + X.height (task i) ≤ X.capacity) :
    X.Valid (solve X task bottom s) ∧
    ∀ t ⊆ s, (lists X task bottom).Independent t →
      X.value (t.image task) ≤ 2*X.value (solve X task bottom s).tasks := by
  obtain ⟨hs,hf,ha⟩ := (lists X task bottom).run_spec (s := s) le_rfl
    (fun i _ => X.profit_nonneg (task i))
  refine ⟨output_valid hf (fun i hi => bounds i (hs hi)),?_⟩
  intro t ht hi
  change _ ≤ 2 * X.value ((selected X task bottom s).image task)
  rw [profit_eq hi,profit_eq (show (lists X task bottom).Independent
    (selected X task bottom s) from hf)]
  exact ha t ht hi

/- At a common time, any stock of distinct names with feasible list
addresses gives an independent comparison. -/
omit [LinearOrder ι] in
theorem independent_of_cut {time : ℚ} {y : τ → ℝ}
    (cut : ∀ i ∈ t, X.Active (task i) time)
    (names : Set.InjOn task t) (agree : ∀ i ∈ t, y (task i) = bottom i)
    (fit : X.Fits (t.image task) y) : (lists X task bottom).Independent t := by
  intro i hi j hj ne hc
  have neq : task i ≠ task j := fun e => ne (names hi hj e)
  have meet := X.meet_of_active (cut i hi) (cut j hj)
  have sep := fit.sep _ (mem_image_of_mem task hi) _ (mem_image_of_mem task hj) neq meet
  rw [agree i hi, agree j hj, ← Rat.cast_add, ← Rat.cast_add] at sep
  have hcross := hc.resolve_left neq
  rcases sep with hl | hr
  · exact hcross.2.not_ge (Rat.cast_le.mp hl)
  · exact hcross.1.not_ge (Rat.cast_le.mp hr)

/-- Combining the deterministic algorithm with any half-profit thinning
onto the lists gives the quarter comparison used in the block argument. -/
theorem quarter {time : ℚ} {y : τ → ℝ} {u : Finset τ}
    (bounds : ∀ i ∈ s, 0 ≤ bottom i ∧ bottom i + X.height (task i) ≤ X.capacity)
    (ht : t ⊆ s) (cut : ∀ i ∈ t, X.Active (task i) time)
    (names : Set.InjOn task t) (agree : ∀ i ∈ t, y (task i) = bottom i)
    (fit : X.Fits (t.image task) y) (half : X.value u ≤ 2*X.value (t.image task)) :
    X.Valid (solve X task bottom s) ∧
      X.value u ≤ 4 * X.value (solve X task bottom s).tasks := by
  obtain ⟨hv,ha⟩ := solve_spec bounds
  exact ⟨hv,by linarith only [half,ha t ht (independent_of_cut cut names agree fit)]⟩

end SAP.Quantitative.LocalRatio
