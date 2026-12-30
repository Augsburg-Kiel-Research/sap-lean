/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-! Dissection DP. An index records exactly those candidates inside the disk
compatible with the boundary list. Two representatives with the same set
have interchangeable solutions. This also removes the need to bound the depth
of the original geometric dissection. -/
namespace SAP.Dissection
open Finset
variable {α : Type} [DecidableEq α]

abbrev Region (α : Type) := Finset α
abbrev Row (α : Type) := List (Region α × Finset α)

structure Rule (α : Type) where
  fixed : Finset α
  children : Finset (Region α)

def Legal (ok : α → α → Prop) (s : Finset α) := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ok i j

def Cross (ok : α → α → Prop) (s t : Finset α) := ∀ i ∈ s, ∀ j ∈ t, i ≠ j ∧ ok i j

structure Sound (ok : α → α → Prop) (A : Region α) (r : Rule α) : Prop where
  here : r.fixed ⊆ A
  valid : Legal ok r.fixed
  inside : ∀ B ∈ r.children, B ⊆ A
  clear : ∀ B ∈ r.children, Cross ok r.fixed B
  apart : ∀ B ∈ r.children, ∀ C ∈ r.children, B ≠ C → Cross ok B C

def join (r : Rule α) (f : Region α → Finset α) := r.fixed ∪ r.children.biUnion f

variable {ok : α → α → Prop} {A : Region α} {r : Rule α} {f : Region α → Finset α}

theorem Sound.subset (hr : Sound ok A r) (hs : ∀ B ∈ r.children, f B ⊆ B) :
    join r f ⊆ A := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact hr.here h
  · obtain ⟨B,hB,h⟩ := mem_biUnion.mp h
    exact hr.inside B hB (hs B hB h)

theorem Sound.legal (hr : Sound ok A r) (sym : ∀ i j, ok i j → ok j i)
    (hs : ∀ B ∈ r.children, f B ⊆ B) (hl : ∀ B ∈ r.children, Legal ok (f B)) :
    Legal ok (join r f) := by
  intro i hi j hj ne
  rcases mem_union.mp hi with u | u <;> rcases mem_union.mp hj with v | v
  · exact hr.valid i u j v ne
  · obtain ⟨B,hB,h⟩ := mem_biUnion.mp v
    exact (hr.clear B hB i u j (hs B hB h)).2
  · obtain ⟨B,hB,h⟩ := mem_biUnion.mp u
    exact sym _ _ (hr.clear B hB j v i (hs B hB h)).2
  · obtain ⟨B,hB,h⟩ := mem_biUnion.mp u
    obtain ⟨C,hC,k⟩ := mem_biUnion.mp v
    by_cases he : B = C
    · subst C; exact hl B hB i h j k ne
    · exact (hr.apart B hB C hC he i (hs B hB h) j (hs C hC k)).2

theorem Sound.cost (hr : Sound ok A r) (hs : ∀ B ∈ r.children, f B ⊆ B) (w : α → ℚ) :
    (join r f).sum w = r.fixed.sum w + ∑ B ∈ r.children, (f B).sum w := by
  have hd : Disjoint r.fixed (r.children.biUnion f) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨B,hB,h⟩ := mem_biUnion.mp hj
    exact (hr.clear B hB i hi i (hs B hB h)).1 rfl
  rw [join,sum_union hd,sum_biUnion]
  intro B hB C hC ne
  exact disjoint_left.mpr fun i hi hj =>
    (hr.apart B hB C hC ne i (hs B hB hi) i (hs C hC hj)).1 rfl

variable (w : α → ℚ) (states : List (Region α)) (rules : Region α → List (Rule α))

def best : List (Finset α) → Finset α
  | [] => ∅
  | a::as =>
    let b := best as
    if b.sum w ≤ a.sum w then a else b

omit [DecidableEq α] in
theorem best_property {P : Finset α → Prop} (hp : P ∅)
    {xs : List (Finset α)} (h : ∀ a ∈ xs, P a) : P (best w xs) := by
  induction xs with
  | nil => exact hp
  | cons a xs ih =>
    simp only [best]
    split
    · exact h a List.mem_cons_self
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

omit [DecidableEq α] in
theorem best_le {xs : List (Finset α)} {s : Finset α} (h : s ∈ xs) :
    s.sum w ≤ (best w xs).sum w := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [best]
    rcases List.mem_cons.mp h with rfl | h
    · split <;> first | exact le_rfl | exact le_of_not_ge (by assumption)
    · split
      · exact le_trans (ih h) (by assumption)
      · exact ih h

def read (r : Row α) (A : Region α) : Finset α := (r.lookup A).getD ∅

def step (prev : Row α) (A : Region α) :=
  best w (read prev A :: (rules A).map (fun r => join r (read prev)))

def table : ℕ → Row α
  | 0 => []
  | n+1 =>
    let prev := table n
    states.map fun A => (A,step w rules prev A)

def solve (n : ℕ) := read (table w states rules n)

theorem width (n : ℕ) : (table w states rules (n+1)).length = states.length := by
  simp [table]

theorem lookup (prev : Row α) (h : A ∈ states) :
    read (states.map fun B => (B,step w rules prev B)) A = step w rules prev A := by
  induction states with
  | nil => simp at h
  | cons B states ih =>
    by_cases he : A = B
    · simp [read,he]
    · simpa only [read,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr he,
        beq_eq_false_iff_ne.mpr (Ne.symm he), Bool.false_eq_true,ite_false] using
        ih ((List.mem_cons.mp h).resolve_left he)

theorem next_eq {n : ℕ} (h : A ∈ states) :
    solve w states rules (n+1) A = step w rules (table w states rules n) A :=
  lookup w states rules _ h

structure System (ok : α → α → Prop) (states : List (Region α))
    (rules : Region α → List (Rule α)) : Prop where
  sym : ∀ i j, ok i j → ok j i
  sound : ∀ A ∈ states, ∀ r ∈ rules A, Sound ok A r
  closed : ∀ A ∈ states, ∀ r ∈ rules A, ∀ B ∈ r.children, B ∈ states

variable {states rules}
theorem safe (sys : System ok states rules) (n : ℕ) (h : A ∈ states) :
    solve w states rules n A ⊆ A ∧ Legal ok (solve w states rules n A) := by
  induction n generalizing A with
  | zero => simp [solve,read,table,Legal]
  | succ n ih =>
    rw [next_eq w states rules h,step]
    apply best_property w (P := fun s => s ⊆ A ∧ Legal ok s)
    · simp [Legal]
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ih h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    have hc (B : Region α) (hB : B ∈ r.children) := ih (sys.closed A h r hr B hB)
    have sr := sys.sound A h r hr
    exact ⟨sr.subset (fun B hB => (hc B hB).1),sr.legal sys.sym
      (fun B hB => (hc B hB).1) (fun B hB => (hc B hB).2)⟩

/-- An arbitrary finite decomposition certified by the rules. -/
inductive Derives (rules : Region α → List (Rule α)) : Region α → Finset α → Prop where
  | empty (A : Region α) : Derives rules A ∅
  | branch {A : Region α} {r : Rule α} (hr : r ∈ rules A) (f : Region α → Finset α)
      (child : ∀ B ∈ r.children, Derives rules B (f B)) : Derives rules A (join r f)

variable {s : Finset α}
theorem Derives.subset (sys : System ok states rules) (h : A ∈ states)
    (d : Derives rules A s) : s ⊆ A := by
  induction d with
  | empty => exact empty_subset _
  | @branch A r hr f child ih =>
    exact (sys.sound A h r hr).subset (fun B hB => ih B hB (sys.closed _ h _ hr B hB))

theorem dominated (h : A ∈ states) (n : ℕ) :
    (0:ℚ) ≤ (solve w states rules n A).sum w := by
  induction n with
  | zero => simp [solve,read,table]
  | succ n ih =>
    rw [next_eq w states rules h,step]
    exact ih.trans (best_le _ List.mem_cons_self)

theorem Sound.same (hr : Sound ok A r) (ha : A ∈ r.children)
    (hs : ∀ B ∈ r.children, f B ⊆ B) : join r f = f A := by
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with h | h
    · exact ((hr.clear A ha i h i (hr.here h)).1 rfl).elim
    · obtain ⟨B,hB,h⟩ := mem_biUnion.mp h
      by_cases e : B = A
      · exact e ▸ h
      · exact ((hr.apart B hB A ha e i (hs B hB h) i (hr.inside B hB (hs B hB h))).1 rfl).elim
  · exact fun hi => mem_union_right _ (mem_biUnion.mpr ⟨A,ha,hi⟩)

/-- The number of candidates suffices as the number of rounds, even if a
partition repeatedly changes its geometry without changing the state. -/
theorem complete (sys : System ok states rules) (h : A ∈ states) (d : Derives rules A s)
    (n : ℕ) (hn : A.card ≤ n) : s.sum w ≤ (solve w states rules n A).sum w := by
  induction d generalizing n with
  | empty => rw [sum_empty]; exact dominated w h n
  | @branch A r hr f child ih =>
    have sr := sys.sound A h r hr
    have hc := sys.closed A h r hr
    have fs (B : Region α) (hB : B ∈ r.children) := (child B hB).subset sys (hc B hB)
    by_cases self : A ∈ r.children
    · rw [sr.same self fs]
      exact ih A self h n hn
    cases n with
    | zero =>
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      have hempty : join r f = ∅ := subset_antisymm (by rw [← he]; exact sr.subset fs) (empty_subset _)
      rw [hempty,sum_empty]
      exact dominated w h 0
    | succ n =>
      have sub (B : Region α) (hB : B ∈ r.children) := (safe w sys n (hc B hB)).1
      have step_le : (join r (solve w states rules n)).sum w ≤
          (solve w states rules (n+1) A).sum w := by
        rw [next_eq w states rules h,step]
        exact best_le w (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
      apply le_trans _ step_le
      rw [sr.cost fs,sr.cost sub]
      apply add_le_add_right
      apply sum_le_sum
      intro B hB
      have ne : B ≠ A := fun he => self (he ▸ hB)
      have lt := card_lt_card (lt_of_le_of_ne (sr.inside B hB : B ≤ A) ne)
      exact ih B hB (hc B hB) n (Nat.le_of_lt_succ (lt.trans_le hn))

end SAP.Dissection
