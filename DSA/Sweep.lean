/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

@[expose] public section

/-!
# A finite search on the active requests

At an arrival, the algorithm tries every possible choice. It keeps a complete
witness for each distinct restriction to the frontier. The frontier of a cut
consists of those processed requests that meet any unprocessed request.
It can be smaller than the active set at the next arrival.

The generic search only needs a decision test on a partial assignment and
a proof of the local replacement property. The specialization at the end of
the file checks disjointness and height for an integral instance.
-/
namespace DSA.Sweep

section Merge

variable {α κ : Type} [DecidableEq κ]

/-- Retain the last witness for each key. -/
def merge (key : α → κ) : List α → List α
  | [] => []
  | x :: xs =>
    let ys := merge key xs
    if key x ∈ ys.map key then ys else x :: ys

theorem merge_sublist (key : α → κ) (xs : List α) :
    (merge key xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [merge]
    split
    · exact ih.cons _
    · exact ih.cons_cons _

theorem merge_nodup (key : α → κ) (xs : List α) :
    ((merge key xs).map key).Nodup := by
  induction xs with
  | nil => simp [merge]
  | cons x xs ih =>
    simp only [merge]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

theorem merge_covers (key : α → κ) {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ y ∈ merge key xs, key y = key x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [merge]
    rcases List.mem_cons.mp hx with rfl | hx
    · split
      · exact List.mem_map.mp (by assumption)
      · exact ⟨x, by simp, rfl⟩
    · obtain ⟨y, hy, he⟩ := ih hx
      split
      · exact ⟨y, hy, he⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

end Merge

section Search

variable {ι : Type} [DecidableEq ι]

/-- `seen` is listed in reverse processing order. -/
def frontier (meet : ι → ι → Prop) [DecidableRel meet] (seen future : List ι) : List ι :=
  seen.filter fun i => future.any fun j => decide (meet i j)

omit [DecidableEq ι] in
theorem mem_frontier {meet : ι → ι → Prop} [DecidableRel meet] {seen future : List ι} {i : ι} :
    i ∈ frontier meet seen future ↔ i ∈ seen ∧ ∃ j ∈ future, meet i j := by
  simp [frontier]

def put (x : ι → Nat) (i : ι) (b : Nat) : ι → Nat := fun j => if j = i then b else x j

def steps (check : List ι → (ι → Nat) → Bool) (cap : Nat)
    (i : ι) (seen : List ι) (xs : List (ι → Nat)) : List (ι → Nat) :=
  xs.flatMap fun x => ((List.range (cap + 1)).map (put x i)).filter (check (i :: seen))

def key (meet : ι → ι → Prop) [DecidableRel meet] (seen future : List ι)
    (x : ι → Nat) : List Nat := (frontier meet seen future).map x

def table (meet : ι → ι → Prop) [DecidableRel meet]
    (check : List ι → (ι → Nat) → Bool) (cap : Nat) :
    List ι → List ι → List (ι → Nat)
  | [], _ => [fun _ => 0]
  | i :: seen, future =>
    let prev := table meet check cap seen (i :: future)
    merge (key meet (i :: seen) future) (steps check cap i seen prev)

/-- Conditions to be proved for the concrete test. The last condition permits
replacing the assignment on all processed requests by a valid one if it agrees
on the neighbors of the arriving request. -/
structure LocalTest (meet : ι → ι → Prop)
    (check : List ι → (ι → Nat) → Bool) (cap : Nat) : Prop where
  empty : check [] (fun _ => 0) = true
  drop : ∀ {i is x}, check (i :: is) x = true → check is x = true
  bounded : ∀ {is x i}, check is x = true → i ∈ is → x i ≤ cap
  replace : ∀ {i is x y}, i ∉ is → check (i :: is) x = true → check is y = true →
    (∀ j ∈ is, meet j i → y j = x j) → check (i :: is) (put y i (x i)) = true

variable {meet : ι → ι → Prop} [DecidableRel meet]
  {check : List ι → (ι → Nat) → Bool} {cap : Nat}
  {seen future : List ι} {x : ι → Nat}

theorem mem_steps {i : ι} {xs : List (ι → Nat)} :
    x ∈ steps check cap i seen xs ↔
      ∃ y ∈ xs, (∃ b ≤ cap, put y i b = x) ∧ check (i :: seen) x = true := by
  simp [steps, Nat.lt_succ_iff]

theorem table_sound (laws : LocalTest meet check cap)
    (hx : x ∈ table meet check cap seen future) : check seen x = true := by
  cases seen with
  | nil =>
    simp [table] at hx
    exact hx.symm ▸ laws.empty
  | cons i is =>
    simp only [table] at hx
    obtain ⟨_, _, _, ok⟩ := mem_steps.mp ((merge_sublist _ _).subset hx)
    exact ok

theorem table_complete (laws : LocalTest meet check cap)
    (hn : seen.Nodup) (hx : check seen x = true) (future : List ι) :
    ∃ y ∈ table meet check cap seen future, key meet seen future y = key meet seen future x := by
  induction seen generalizing future with
  | nil => exact ⟨(fun _ => 0), by simp [table], rfl⟩
  | cons i is ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨y, hy, he⟩ := ih hn' (laws.drop hx) (i :: future)
    have agree := List.map_inj_left.mp he
    have hz : put y i (x i) ∈ steps check cap i is (table meet check cap is (i :: future)) := by
      refine mem_steps.mpr ⟨y, hy, ⟨x i, laws.bounded hx (by simp), rfl⟩,
        laws.replace hi hx (table_sound laws hy) ?_⟩
      intro j hj hm
      exact agree j (mem_frontier.mpr ⟨hj, i, by simp, hm⟩)
    obtain ⟨z, hz', hze⟩ := merge_covers (key meet (i :: is) future) hz
    refine ⟨z, hz', hze.trans (List.map_congr_left ?_)⟩
    intro j hj
    obtain ⟨hjs, k, hk, hm⟩ := mem_frontier.mp hj
    by_cases h : j = i
    · simp [put, h]
    · have hjs' := (List.mem_cons.mp hjs).resolve_left h
      rw [put, ite_eq_right h]
      exact agree j (mem_frontier.mpr ⟨hjs', k, List.mem_cons_of_mem _ hk, hm⟩)

/-- Enumerated only to bound the number of keys. -/
private def words (cap : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words cap n).flatMap fun w => (List.range (cap+1)).map fun b => b :: w

private theorem words_length (c n : Nat) : (words c n).length = (c+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words, List.length_flatMap, List.length_map, List.length_range, List.map_const',
      List.sum_replicate_nat, ih, Nat.pow_succ]

omit [DecidableEq ι] in
private theorem key_in_words (xs : List ι) (h : ∀ i ∈ xs, x i ≤ cap) :
    xs.map x ∈ words cap xs.length := by
  induction xs with
  | nil => simp [words]
  | cons i is ih =>
    refine List.mem_flatMap.mpr ⟨_, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), ?_⟩
    exact List.mem_map.mpr ⟨x i, List.mem_range.mpr (Nat.lt_succ_iff.mpr (h i (by simp))), rfl⟩

theorem distinct_keys (meet : ι → ι → Prop) [DecidableRel meet]
    (check : List ι → (ι → Nat) → Bool) (cap : Nat) (seen future : List ι) :
    ((table meet check cap seen future).map (key meet seen future)).Nodup := by
  cases seen with
  | nil => simp [table]
  | cons i is => exact merge_nodup _ _

theorem table_size (laws : LocalTest meet check cap) (seen future : List ι) :
    (table meet check cap seen future).length ≤ (cap+1)^(frontier meet seen future).length := by
  rw [← words_length, ← List.length_map (f := key meet seen future)]
  apply (distinct_keys meet check cap seen future).length_le_of_subset
  intro k hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
  exact key_in_words _ (fun i hi => laws.bounded (table_sound laws hx) (mem_frontier.mp hi).1)

theorem steps_size (check : List ι → (ι → Nat) → Bool) (cap : Nat)
    (i : ι) (seen : List ι) (xs : List (ι → Nat)) :
    (steps check cap i seen xs).length ≤ xs.length * (cap+1) := by
  induction xs with
  | nil => simp [steps]
  | cons x xs ih =>
    rw [steps, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.add_le_add ih
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

end Search

section Integral

variable {ι : Type}

/-- Each bottom is fixed for the entire lifetime. Distinct indices may have
identical lifetimes and heights. -/
def Valid (meet : ι → ι → Prop) (h : ι → Nat) (H : Nat) (ids : List ι) (x : ι → Nat) : Prop :=
  (∀ i ∈ ids, x i + h i ≤ H) ∧
  (∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → meet i j → x i + h i ≤ x j ∨ x j + h j ≤ x i)

abbrev touches (meet : ι → ι → Prop) (i j : ι) : Prop := meet i j ∨ meet j i

variable [DecidableEq ι]

def fits (meet : ι → ι → Prop) [DecidableRel meet] (h : ι → Nat) (H : Nat)
    (ids : List ι) (x : ι → Nat) : Bool :=
  decide (Valid meet h H ids x) (self := by unfold Valid; infer_instance)

variable {meet : ι → ι → Prop} [DecidableRel meet] {h : ι → Nat} {H : Nat}
    {ids : List ι} {x : ι → Nat}

@[simp] theorem fits_iff : fits meet h H ids x = true ↔ Valid meet h H ids x := by
  simp [fits]

theorem fits_local (meet : ι → ι → Prop) [DecidableRel meet] (h : ι → Nat) (H : Nat) :
    LocalTest (touches meet) (fits meet h H) H where
  empty := by simp [Valid]
  drop := by
    intro i is x hx
    obtain ⟨hb, hp⟩ := fits_iff.mp hx
    exact fits_iff.mpr ⟨fun j hj => hb j (List.mem_cons_of_mem _ hj),
      fun j hj k hk => hp j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)⟩
  bounded := by
    intro is x i hx hi
    exact Nat.le_of_add_right_le ((fits_iff.mp hx).1 i hi)
  replace := by
    intro i is x y hn hx hy agree
    obtain ⟨hxb, hxp⟩ := fits_iff.mp hx
    obtain ⟨hyb, hyp⟩ := fits_iff.mp hy
    have old : ∀ j ∈ is, put y i (x i) j = y j := by
      intro j hj
      have hji : j ≠ i := fun e => hn (e ▸ hj)
      simp [put, hji]
    have new : put y i (x i) i = x i := by simp [put]
    refine fits_iff.mpr ⟨?_, ?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j
        rw [new]
        exact hxb _ hj
      · have ho := (List.mem_cons.mp hj).resolve_left he
        rw [old j ho]
        exact hyb j ho
    · intro j hj k hk hjk hm
      by_cases he : j = i
      · subst j
        have hko := (List.mem_cons.mp hk).resolve_left (Ne.symm hjk)
        rw [new, old k hko, agree k hko (Or.inr hm)]
        exact hxp _ hj _ hk hjk hm
      have hjo := (List.mem_cons.mp hj).resolve_left he
      rw [old j hjo]
      by_cases he' : k = i
      · subst k
        rw [new, agree j hjo (Or.inl hm)]
        exact hxp _ hj _ hk hjk hm
      have hko := (List.mem_cons.mp hk).resolve_left he'
      rw [old k hko]
      exact hyp _ hjo _ hko hjk hm

/-- Process the requests in the given order and return one assignment. -/
def solve (meet : ι → ι → Prop) [DecidableRel meet] (h : ι → Nat) (H : Nat)
    (ids : List ι) : Option (ι → Nat) :=
  (table (touches meet) (fits meet h H) H ids.reverse []).head?

theorem solve_sound (hs : solve meet h H ids = some x) : Valid meet h H ids x := by
  have hx : x ∈ table (touches meet) (fits meet h H) H ids.reverse [] :=
    List.mem_of_mem_head? hs
  simpa [Valid] using fits_iff.mp (table_sound (fits_local meet h H) hx)

theorem solve_complete (hn : ids.Nodup) (hx : Valid meet h H ids x) :
    ∃ y, solve meet h H ids = some y := by
  have hr : ids.reverse.Nodup :=
    List.pairwise_reverse.mpr (List.Pairwise.imp (fun hv => Ne.symm hv) hn)
  have hv : fits meet h H ids.reverse x = true := by simpa [Valid] using hx
  obtain ⟨y, hy, _⟩ := table_complete (fits_local meet h H) hr hv []
  unfold solve
  cases ht : table (touches meet) (fits meet h H) H ids.reverse [] with
  | nil => simp [ht] at hy
  | cons a l => exact ⟨a, rfl⟩

/-- Try capacities in increasing order and retain the successful witness. -/
def optimize (meet : ι → ι → Prop) [DecidableRel meet] (h : ι → Nat) (upper : Nat)
    (ids : List ι) : Option (Nat × (ι → Nat)) :=
  (List.range (upper + 1)).findSome? fun C => (solve meet h C ids).map (fun y => (C, y))

theorem optimize_complete {upper : Nat} (hn : ids.Nodup) (hx : Valid meet h upper ids x) :
    ∃ C y, optimize meet h upper ids = some (C, y) := by
  obtain ⟨y, hy⟩ := solve_complete hn hx
  cases ho : optimize meet h upper ids with
  | none =>
    have hn' := List.findSome?_eq_none_iff.mp ho upper (List.mem_range.mpr (by omega))
    simp [hy] at hn'
  | some v => exact ⟨v.1, v.2, rfl⟩

theorem optimize_sound {upper : Nat} (hn : ids.Nodup)
    (ho : optimize meet h upper ids = some (H, x)) :
    H ≤ upper ∧ Valid meet h H ids x ∧ ∀ T y, Valid meet h T ids y → H ≤ T := by
  obtain ⟨as, C, bs, he, hs, hno⟩ := List.findSome?_eq_some_iff.mp ho
  obtain ⟨y, hy, hv⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  have hm : C ∈ List.range (upper+1) := by rw [he]; simp
  have hC := Nat.lt_succ_iff.mp (List.mem_range.mp hm)
  refine ⟨hC, solve_sound hy, ?_⟩
  intro T z hz
  by_cases h : C ≤ T
  · exact h
  have hm' : T ∈ List.range (upper+1) := List.mem_range.mpr (by omega)
  have ho' : (List.range (upper+1)).Pairwise (· < ·) := List.pairwise_lt_range
  rw [he] at hm' ho'
  have ht : T ∈ as := by
    rcases List.mem_append.mp hm' with hmem | hmem
    · exact hmem
    rcases List.mem_cons.mp hmem with heq | hmem
    · omega
    · have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp ho').2.1).1 T hmem
      omega
  obtain ⟨w, hw⟩ := solve_complete hn hz
  have hn' := hno T ht
  simp [hw] at hn'

end Integral
end DSA.Sweep
