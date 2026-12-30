/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsRecords

@[expose] public section

/-!
# Correctness of all token tests on a play

The most recent arrival is at the head of the list. Decisions may be
adaptive. The bound for a prescribed comparison concerns its full
token sample, even if the actual play would stop at an earlier test.
-/

namespace SAP.Cells.Trace

structure Arrival (κ : Type) where
  start : ℕ
  last : ℕ
  cell : κ
  copies : ℕ

variable {κ : Type} [DecidableEq κ]

def atMost (t : ℕ) (xs : List (Arrival κ)) := ∀ a ∈ xs, a.start ≤ t

inductive Ordered (m : ℕ) : List (Arrival κ) → Prop where
  | nil : Ordered m []
  | cons {xs a} (tail : Ordered m xs) (time : atMost a.start xs)
      (length : a.start ≤ a.last) (ends : a.last < m) : Ordered m (a::xs)

def live (c : κ) (t : ℕ) : List (Arrival κ) → ℕ
  | [] => 0
  | a::xs => live c t xs +
      if c = a.cell ∧ a.start ≤ t ∧ t ≤ a.last then a.copies else 0

def used (c : κ) (t : ℕ) (xs : List (Arrival κ)) :=
  ∃ a ∈ xs, c = a.cell ∧ a.start ≤ t ∧ t ≤ a.last

def advance (d : ℕ) (q : κ → RecordState) (a : Arrival κ) (c : κ) :=
  let r := (q c).expire d a.start
  if c = a.cell then r.accept d a.last a.copies else r

def record (d : ℕ) : List (Arrival κ) → κ → RecordState
  | [] => fun _ => RecordState.empty
  | a::xs => advance d (record d xs) a

variable {d m t u : ℕ} {a : Arrival κ} {xs : List (Arrival κ)}

omit [DecidableEq κ] in
theorem head_time (h : atMost a.start xs) : atMost a.start (a::xs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact le_rfl
  · exact h b hb

theorem Ordered.valid (ho : Ordered m xs) (hm : m ≤ 2^d) (ht : atMost t xs) (c : κ) :
    RecordState.Valid d t m ((record d xs c).expire d t)
      (fun u => live c u xs) (fun u => used c u xs) := by
  induction ho generalizing t with
  | nil =>
    have he : (record d ([] : List (Arrival κ)) c).expire d t = RecordState.empty := by
      simp [record,RecordState.expire,RecordState.empty]
    rw [he]
    simpa [used,live] using RecordState.start d t m
  | @cons xs a _ ha hv he ih =>
    have hat := ht a List.mem_cons_self
    have old := ih ha
    rw [record,advance]
    by_cases hc : c = a.cell
    · simp only [ite_eq_left hc]
      have h := (old.accept hv he hm a.copies).expire hat
      refine ⟨?_,h.endpoint,?_⟩
      · have hall (u : ℕ) (hu : t ≤ u) :
            live c u (a::xs) = live c u xs + if u ≤ a.last then a.copies else 0 := by
          simp [live,hc,hat.trans hu]
        exact ⟨h.count.clean,fun v h' => by rw [hall v h']; exact h.count.below v h',
          fun v h' => by rw [hall v h']; exact h.count.above v h'⟩
      · intro u hu
        rw [h.exact_use u hu]
        simp [used,hc,hat.trans hu,or_comm]
    · simp only [ite_eq_right hc]
      have h := old.expire hat
      refine ⟨?_,h.endpoint,?_⟩
      · simpa [live,hc] using h.count
      · intro u hu
        rw [h.exact_use u hu]
        simp [used,hc]

/-- At a new slot the stored endpoint test is equivalent to availability
for all assignments, even those rounded down to zero tokens. -/
theorem availability (ho : Ordered m xs) (hm : m ≤ 2^d) (ht : atMost t xs)
    (openCell : κ → Prop) :
    (∀ c, t < (record d xs c).stop → openCell c) ↔
      (∀ a ∈ xs, t ≤ a.last → openCell a.cell) := by
  constructor
  · intro h a ha hl
    apply h
    exact ((ho.valid hm ht a.cell).exact_use t le_rfl).mpr ⟨a,ha,rfl,ht a ha,hl⟩
  · intro h c hc
    obtain ⟨a,ha,rfl,_,hl⟩ := ((ho.valid hm ht c).exact_use t le_rfl).mp hc
    exact h a ha hl

def pass (d : ℕ) (η L : ℚ) (t : ℕ) (q : κ → RecordState) :=
  ∀ c, (((q c).expire d t).tree.size : ℚ) ≤ (1-4*η)*L

def checked (d : ℕ) (η L : ℚ) : List (Arrival κ) → Prop
  | [] => True
  | a::xs => checked d η L xs ∧ pass d η L a.start (record d (a::xs))

theorem live_tail (c : κ) (t : ℕ) (a : Arrival κ) (xs : List (Arrival κ)) :
    live c t xs ≤ live c t (a::xs) := by
  rw [live]
  exact Nat.le_add_right _ _

omit [DecidableEq κ] in
theorem atMost.trans (ht : atMost t xs) (hu : t ≤ u) : atMost u xs :=
  fun a ha => (ht a ha).trans hu

theorem live_later (ht : atMost t xs) (hu : t ≤ u) (c : κ) :
    live c u xs ≤ live c t xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    have ha := ht a List.mem_cons_self
    have h := ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))
    rw [live,live]
    apply Nat.add_le_add h
    split
    · rename_i hyes
      rw [ite_eq_left ⟨hyes.1,ha,hu.trans hyes.2.2⟩]
    · exact Nat.zero_le _

variable {η L : ℚ}

theorem checked_safe (ho : Ordered m xs) (hm : m ≤ 2^d) (h : checked d η L xs)
    (hη : η ≤ 1/32) (hL : 0 ≤ L) (c : κ) (t : ℕ) :
    (live c t xs : ℚ) ≤ (1-4*η)*L := by
  induction ho with
  | nil =>
    rw [live,Nat.cast_zero]
    exact mul_nonneg (by linarith) hL
  | @cons xs a tail ha hv he ih =>
    rw [checked] at h
    by_cases ht : a.start ≤ t
    · have htime := head_time ha
      have hh := (Ordered.cons tail ha hv he).valid hm htime c
      have hle : (live c t (a::xs):ℚ) ≤ live c a.start (a::xs) :=
        by exact_mod_cast live_later htime ht c
      exact hle.trans (hh.count.safe (h.2 c))
    · simpa [live,ht] using ih h.1

theorem check_comparison (ho : Ordered m xs) (hm : m ≤ 2^d) (hd : (d:ℚ) ≤ η*L)
    (hl : ∀ c t, (live c t xs : ℚ) ≤ (1-5*η)*L) : checked d η L xs := by
  induction ho with
  | nil => trivial
  | @cons xs a tail ha hv he ih =>
    have hp (c : κ) (t : ℕ) : (live c t xs:ℚ) ≤ live c t (a::xs) :=
      by exact_mod_cast live_tail c t a xs
    refine ⟨ih (fun c t => (hp c t).trans (hl c t)),fun c => ?_⟩
    exact ((Ordered.cons tail ha hv he).valid hm (head_time ha) c).count.accept hd (hl c _)

end SAP.Cells.Trace
