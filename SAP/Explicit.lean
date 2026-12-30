/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under the Apache 2.0 license as described in the file LICENSE.
The local replacement argument adapts DSA/Sweep.lean to rejection,
rational coordinates and task-specific permissions.
-/
module

public import SAP.Profiles

@[expose] public section

/-! The explicit rectangle sweep. Zero rejects a task. A positive code
is the one-based index of an address in the supplied finite list.
The permission test can exclude tasks or restrict their positions. -/
namespace SAP.Explicit

open DSA.Sweep
variable {ι : Type} [DecidableEq ι] (X : Instance ι) (G : List ℚ) (ok : ι → ℚ → Bool)

def addr (G : List ℚ) (k : ℕ) := G[k-1]?.getD 0

def pay (i : ι) (k : ℕ) : ℚ := if k = 0 then 0 else X.profit i

def Good (ids : List ι) (x : ι → ℕ) : Prop :=
  (∀ i ∈ ids, x i ≤ G.length ∧ (x i ≠ 0 →
    ok i (addr G (x i)) ∧ 0 ≤ addr G (x i) ∧ addr G (x i) + X.height i ≤ X.capacity)) ∧
  (∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → X.Meet i j → x i ≠ 0 → x j ≠ 0 →
    addr G (x i) + X.height i ≤ addr G (x j) ∨ addr G (x j) + X.height j ≤ addr G (x i))

def check (ids : List ι) (x : ι → ℕ) :=
  decide (Good X G ok ids x) (self := by unfold Good; infer_instance)

@[simp] theorem check_iff {ids : List ι} {x : ι → ℕ} :
    check X G ok ids x = true ↔ Good X G ok ids x := by simp [check]

theorem localTest : LocalTest (touches X.Meet) (check X G ok) G.length where
  empty := by simp [Good]
  drop := by
    intro i is x hx
    obtain ⟨hb, hp⟩ := (check_iff _ _ _).mp hx
    exact (check_iff _ _ _).mpr ⟨fun j hj => hb j (List.mem_cons_of_mem _ hj),
      fun j hj k hk => hp j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)⟩
  bounded := by
    intro is x i hx hi
    exact (((check_iff _ _ _).mp hx).1 i hi).1
  replace := by
    intro i is x y hn hx hy agree
    obtain ⟨hxb, hxp⟩ := (check_iff _ _ _).mp hx
    obtain ⟨hyb, hyp⟩ := (check_iff _ _ _).mp hy
    have old : ∀ j ∈ is, put y i (x i) j = y j := by
      intro j hj
      have hji : j ≠ i := fun e => hn (e ▸ hj)
      simp [put, hji]
    have new : put y i (x i) i = x i := by simp [put]
    refine (check_iff _ _ _).mpr ⟨?_, ?_⟩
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

def decode (ids : List ι) (x : ι → ℕ) : Answer ι :=
  ⟨ids.toFinset.filter (fun i => x i ≠ 0), fun i => addr G (x i)⟩

@[simp] theorem selected {ids : List ι} {x : ι → ℕ} {i : ι} :
    i ∈ (decode G ids x).tasks ↔ i ∈ ids ∧ x i ≠ 0 := by simp [decode]

theorem score_eq {ids : List ι} (hn : ids.Nodup) (x : ι → ℕ) :
    X.value (decode G ids x).tasks = Sweep.score (pay X) ids x := by
  simp only [Instance.value,decode,Finset.sum_filter,List.sum_toFinset _ hn,Sweep.score,pay]
  simp [ite_not]

variable {X G ok} {ids : List ι} {x : ι → ℕ}

theorem Good.valid (h : Good X G ok ids x) : X.Valid (decode G ids x) := by
  constructor
  · intro i hi
    obtain ⟨hi',hne⟩ := (selected G).mp hi
    exact Rat.cast_nonneg.mpr (((h.1 i hi').2 hne).2.1)
  · intro i hi
    obtain ⟨hi',hne⟩ := (selected G).mp hi
    rw [← Rat.cast_add]
    exact Rat.cast_le.mpr (((h.1 i hi').2 hne).2.2)
  · intro i hi j hj ne hm
    obtain ⟨hi',h₁⟩ := (selected G).mp hi
    obtain ⟨hj',h₂⟩ := (selected G).mp hj
    rw [← Rat.cast_add,← Rat.cast_add]
    exact (h.2 i hi' j hj' ne hm h₁ h₂).imp Rat.cast_le.mpr Rat.cast_le.mpr

/-- Admissibility of a specific comparison answer on the grid. -/
def Allowed (X : Instance ι) (G : List ℚ) (ok : ι → ℚ → Bool)
    (ids : List ι) (a : Answer ι) : Prop :=
  X.Valid a ∧ ∀ i ∈ a.tasks, i ∈ ids ∧ a.addr i ∈ G ∧ ok i (a.addr i)

theorem Good.allowed (h : Good X G ok ids x) : Allowed X G ok ids (decode G ids x) := by
  refine ⟨h.valid,?_⟩
  intro i hi
  obtain ⟨hi',hne⟩ := (selected G).mp hi
  obtain ⟨hb,hok⟩ := h.1 i hi'
  refine ⟨hi',?_,(hok hne).1⟩
  have ht : x i - 1 < G.length := by omega
  simp only [decode,addr,List.getElem?_eq_getElem ht,Option.getD_some]
  exact List.getElem_mem _

def encode (G : List ℚ) (a : Answer ι) (i : ι) : ℕ :=
  if i ∈ a.tasks then G.idxOf (a.addr i) + 1 else 0

variable {a : Answer ι}

theorem Allowed.encode_eq (h : Allowed X G ok ids a) {i : ι} (hi : i ∈ a.tasks) :
    addr G (encode G a i) = a.addr i := by
  have ht := List.idxOf_lt_length_iff.mpr (h.2 i hi).2.1
  simp [addr,encode,hi,List.getElem?_eq_getElem ht,List.getElem_idxOf ht]

@[simp] theorem encode_ne (G : List ℚ) (a : Answer ι) (i : ι) :
    encode G a i ≠ 0 ↔ i ∈ a.tasks := by simp [encode]

theorem Allowed.good (h : Allowed X G ok ids a) : Good X G ok ids (encode G a) := by
  constructor
  · intro i _
    constructor
    · unfold encode
      split
      next hi => exact List.idxOf_lt_length_iff.mpr (h.2 i hi).2.1
      next => exact Nat.zero_le _
    · intro hn
      have hi := (encode_ne _ _ _).mp hn
      rw [h.encode_eq hi]
      refine ⟨(h.2 i hi).2.2, Rat.cast_nonneg.mp (h.1.bottom i hi),?_⟩
      exact_mod_cast h.1.top i hi
  · intro i _ j _ ne hm h₁ h₂
    have hi := (encode_ne _ _ _).mp h₁
    have hj := (encode_ne _ _ _).mp h₂
    rw [h.encode_eq hi,h.encode_eq hj]
    exact_mod_cast h.1.sep i hi j hj ne hm

theorem Allowed.tasks (h : Allowed X G ok ids a) :
    (decode G ids (encode G a)).tasks = a.tasks := by
  ext i
  rw [selected,encode_ne,and_iff_right_iff_imp]
  exact fun hi => (h.2 i hi).1

end SAP.Explicit
