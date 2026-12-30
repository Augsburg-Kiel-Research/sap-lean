/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

@[expose] public section

/-!
# Alternating strips at a common slot

Requests are identified by their labels. The two orderings are increasing start
and decreasing finish. For each query time the active labels of a cohort form
an initial segment in at least one of the two orderings. All load estimates are
pointwise and count only the rows of boxes with an active member.

The algorithm reserves two extreme sets, then alternates strips. In a strip
selected in one ordering the batches are formed in the opposite ordering.
-/

namespace DSA.Box

variable {α : Type}

/-- A deterministic reordering which neither loses nor duplicates labels. -/
structure Order (α : Type) where
  sort : List α → List α
  perm : ∀ xs, (sort xs).Perm xs

/-- An active label implies activity of every preceding label. -/
def Front (p : α → Bool) (xs : List α) : Prop :=
  xs.Pairwise (fun i j => p j = true → p i = true)

def Order.initial (o : Order α) (p : α → Bool) : Prop :=
  ∀ xs, Front p (o.sort xs)

/-- Load of a list of unit requests. -/
def units (p : α → Bool) (xs : List α) : Nat := (xs.filter p).length

/-- Committed rows of boxes with at least one active request. -/
def rows (b : Nat) (p : α → Bool) (bs : List (List α)) : Nat :=
  b * units (fun batch => batch.any p) bs

@[simp] theorem units_nil (p : α → Bool) : units p [] = 0 := by
  simp [units]

theorem units_append (p : α → Bool) (xs ys : List α) :
    units p (xs ++ ys) = units p xs + units p ys := by
  simp [units]

theorem units_perm (p : α → Bool) {xs ys : List α} (e : xs.Perm ys) :
    units p xs = units p ys := (e.filter p).length_eq

theorem units_split (p : α → Bool) (n : Nat) (xs : List α) :
    units p (xs.take n) + units p (xs.drop n) = units p xs := by
  rw [← units_append, List.take_append_drop]

theorem units_pos {p : α → Bool} {xs : List α} :
    0 < units p xs ↔ ∃ x ∈ xs, p x = true := by
  simp [units, List.length_pos_iff]

@[simp] theorem rows_nil (b : Nat) (p : α → Bool) : rows b p [] = 0 := by
  simp [rows]

theorem rows_append (b : Nat) (p : α → Bool) (xs ys : List (List α)) :
    rows b p (xs ++ ys) = rows b p xs + rows b p ys := by
  simp [rows, units_append, Nat.mul_add]

theorem rows_cons (b : Nat) (p : α → Bool) (xs : List α) (bs : List (List α)) :
    rows b p (xs :: bs) ≤ b + rows b p bs := by
  simp only [rows, units, List.filter_cons]
  split <;> simp [Nat.mul_add, Nat.add_comm]

theorem rows_zero {p : α → Bool} {bs : List (List α)} (b : Nat)
    (h : units p bs.flatten = 0) : rows b p bs = 0 := by
  suffices units (fun x : List α => x.any p) bs = 0 by simp [rows, this]
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨ys,hy,hany⟩ := units_pos.mp hpos
  obtain ⟨x,hx,hp⟩ := List.any_eq_true.mp hany
  have hh : 0 < units p bs.flatten :=
    units_pos.mpr ⟨x,List.mem_flatten.mpr ⟨ys,hy,hx⟩,hp⟩
  omega

theorem front_take {p : α → Bool} {xs : List α} {n : Nat}
    (h : Front p xs) (ha : 0 < units p (xs.drop n)) : units p (xs.take n) = n := by
  obtain ⟨x,hx,hp⟩ := units_pos.mp ha
  have hs : Front p (xs.take n ++ xs.drop n) := by simpa using h
  have hall : ∀ y ∈ xs.take n, p y = true :=
    fun y hy => (List.pairwise_append.mp hs).2.2 y hy x hx hp
  have hlen : 0 < (xs.drop n).length :=
    List.length_pos_of_mem hx
  simp only [List.length_drop] at hlen
  rw [units, List.filter_eq_self.mpr hall, List.length_take]
  omega

/-- Make at most `k` consecutive batches of size `b`, stopping at the end. -/
def batches (b : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | k+1, xs =>
    if xs.isEmpty then [] else xs.take b :: batches b k (xs.drop b)

theorem batches_flatten {b k : Nat} {xs : List α} (hl : xs.length ≤ b * k) :
    (batches b k xs).flatten = xs := by
  induction k generalizing xs with
  | zero =>
    simp at hl
    simp [batches, hl]
  | succ k ih =>
    rw [batches]
    split
    · rename_i h
      simp [List.isEmpty_iff.mp h]
    · rw [List.flatten_cons, ih, List.take_append_drop]
      rw [List.length_drop]
      rw [Nat.mul_succ] at hl
      omega

/-- All boxes are nonempty and contain at most the prescribed number of labels. -/
def Sized (b : Nat) (bs : List (List α)) : Prop :=
  ∀ xs ∈ bs, 0 < xs.length ∧ xs.length ≤ b

theorem batches_sized {b : Nat} (hb : 0 < b) (k : Nat) (xs : List α) :
    Sized b (batches b k xs) := by
  induction k generalizing xs with
  | zero => simp [Sized, batches]
  | succ k ih =>
    rw [batches]
    split
    · simp [Sized]
    · rename_i h
      have hlen : 0 < xs.length :=
        List.length_pos_iff.mpr (fun he => h (List.isEmpty_iff.mpr he))
      intro ys hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [List.length_take]
        omega
      · exact ih _ _ hy

theorem batches_rows (b k : Nat) (p : α → Bool) (xs : List α) :
    rows b p (batches b k xs) ≤ b * k := by
  induction k generalizing xs with
  | zero => simp [batches]
  | succ k ih =>
    rw [batches, Nat.mul_succ]
    split
    · simp
    · exact Nat.le_trans (rows_cons _ _ _ _) (by have := ih (xs.drop b); omega)

/-- When the active labels come first only the boundary batch can waste rows. -/
theorem batches_front {b k : Nat} {p : α → Bool} {xs : List α}
    (hl : xs.length ≤ b * k) (hf : Front p xs) :
    rows b p (batches b k xs) ≤ units p xs + b := by
  induction k generalizing xs with
  | zero => simp [batches]
  | succ k ih =>
    rw [batches]
    split
    · simp
    apply Nat.le_trans (rows_cons _ _ _ _)
    have hl' : (xs.drop b).length ≤ b * k := by
      rw [List.length_drop]
      rw [Nat.mul_succ] at hl
      omega
    by_cases h : 0 < units p (xs.drop b)
    · have h₁ := front_take hf h
      have h₂ := units_split p b xs
      have h₃ := ih hl' (List.Pairwise.drop hf)
      omega
    · have hz : units p (batches b k (xs.drop b)).flatten = 0 := by
        rw [batches_flatten hl']
        omega
      rw [rows_zero b hz]
      omega

/-- Take one strip in ordering A and batch it in ordering B, then switch roles. -/
def strips (b s : Nat) : Nat → Order α → Order α → List α → List (List α)
  | 0, _, _, _ => []
  | n+1, A, B, xs =>
    let ys := A.sort xs
    batches b s (B.sort (ys.take (b*s))) ++ strips b s n B A (ys.drop (b*s))

theorem strips_sized {b : Nat} (hb : 0 < b) (s n : Nat) (A B : Order α) (xs : List α) :
    Sized b (strips b s n A B xs) := by
  induction n generalizing A B xs with
  | zero => simp [Sized, strips]
  | succ n ih =>
    intro ys hy
    rw [strips, List.mem_append] at hy
    exact hy.elim (batches_sized hb s _ ys) (ih B A _ ys)

theorem strips_perm {b s n : Nat} (A B : Order α) {xs : List α}
    (hl : xs.length ≤ b*s*n) : (strips b s n A B xs).flatten.Perm xs := by
  induction n generalizing A B xs with
  | zero =>
    simp at hl
    simp [strips, hl]
  | succ n ih =>
    have h₁ : (B.sort ((A.sort xs).take (b*s))).length ≤ b*s := by
      rw [(B.perm _).length_eq, List.length_take]
      omega
    have h₂ : ((A.sort xs).drop (b*s)).length ≤ b*s*n := by
      rw [List.length_drop, (A.perm _).length_eq]
      rw [Nat.mul_succ] at hl
      omega
    rw [strips, List.flatten_append, batches_flatten h₁]
    apply ((B.perm _).append (ih B A h₂)).trans
    rw [List.take_append_drop]
    exact A.perm xs

/-- The extra batch in the second estimate pays for starting in the wrong order. -/
theorem strips_rows {b s n : Nat} (A B : Order α) (p : α → Bool) {xs : List α}
    (hl : xs.length ≤ b*s*n) :
    (A.initial p → s * rows b p (strips b s n A B xs) ≤
      (s+1) * units p xs + s * (b*s)) ∧
    (B.initial p → s * rows b p (strips b s n A B xs) ≤
      (s+1) * units p xs + s * (b*s) + s*b) := by
  induction n generalizing A B xs with
  | zero => simp [strips]
  | succ n ih =>
    let ys := A.sort xs
    let head := ys.take (b*s)
    let rest := ys.drop (b*s)
    let first := batches b s (B.sort head)
    let tail := strips b s n B A rest
    have hhead : (B.sort head).length ≤ b*s := by
      rw [(B.perm _).length_eq, List.length_take]
      omega
    have hrest : rest.length ≤ b*s*n := by
      dsimp [rest, ys]
      rw [List.length_drop, (A.perm _).length_eq]
      rw [Nat.mul_succ] at hl
      omega
    have hsum : units p xs = units p head + units p rest := by
      rw [← units_perm p (A.perm xs)]
      exact (units_split p (b*s) ys).symm
    have hrows : rows b p (strips b s (n+1) A B xs) = rows b p first + rows b p tail :=
      rows_append b p first tail
    rw [hrows, hsum, Nat.mul_add, Nat.mul_add]
    constructor
    · intro ha
      have hh : s * rows b p first ≤ s * (b*s) :=
        Nat.mul_le_mul_left s (batches_rows b s p (B.sort head))
      by_cases hr : 0 < units p rest
      · have he : units p head = b*s := front_take (ha xs) hr
        have ht : s * rows b p tail ≤ (s+1) * units p rest + s * (b*s) + s*b :=
          (ih B A hrest).2 ha
        rw [he, Nat.succ_mul s (b*s)]
        rw [Nat.mul_comm s b] at ht
        omega
      · have hz : units p tail.flatten = 0 := by
          rw [units_perm p (strips_perm B A hrest)]
          omega
        rw [rows_zero b hz, Nat.mul_zero]
        omega
    · intro hb
      have hh := Nat.mul_le_mul_left s (batches_front hhead (hb head))
      rw [units_perm p (B.perm head), Nat.mul_add] at hh
      have ht : s * rows b p tail ≤ (s+1) * units p rest + s * (b*s) :=
        (ih B A hrest).1 hb
      rw [Nat.succ_mul s (units p head)]
      change s * rows b p first ≤ s * units p head + s*b at hh
      omega

/-- The requests set aside are kept individually. Every other request is
assigned to one box and can use its list position within that box as address. -/
structure Cohort (α : Type) where
  residual : List α
  ordinary : List (List α)
deriving Repr

def group (b s : Nat) (A B : Order α) (xs : List α) : Cohort α :=
  let m := b*s*s
  let ys := A.sort xs
  let zs := B.sort (ys.drop m)
  let rest := zs.drop m
  ⟨ys.take m ++ zs.take m, strips b s rest.length A B rest⟩

theorem strips_fuel {b s : Nat} (hb : 0 < b) (hs : 0 < s) (xs : List α) :
    xs.length ≤ b*s*xs.length := by
  simpa using Nat.mul_le_mul_right xs.length (Nat.mul_pos hb hs)

theorem group_perm {b s : Nat} (hb : 0 < b) (hs : 0 < s) (A B : Order α) (xs : List α) :
    ((group b s A B xs).residual ++ (group b s A B xs).ordinary.flatten).Perm xs := by
  let m := b*s*s
  let ys := A.sort xs
  let zs := B.sort (ys.drop m)
  have hp := strips_perm A B (strips_fuel hb hs (zs.drop m))
  unfold group
  dsimp only
  apply ((List.Perm.refl _).append hp).trans
  rw [List.append_assoc, List.take_append_drop]
  apply ((List.Perm.refl _).append (B.perm _)).trans
  rw [List.take_append_drop]
  exact A.perm xs

theorem group_sized {b : Nat} (hb : 0 < b) (s : Nat) (A B : Order α) (xs : List α) :
    Sized b (group b s A B xs).ordinary :=
  strips_sized hb s _ A B _

theorem group_residual (b s : Nat) (A B : Order α) (xs : List α) :
    (group b s A B xs).residual.length ≤ 2 * (b*s*s) := by
  simp only [group, List.length_append, List.length_take]
  omega

/-- Load of the ordinary boxes together with the active residual requests.
The stronger factor 2 here implies the factor 4 used in the paper. -/
theorem group_rows {b s : Nat} (hb : 0 < b) (hs : 0 < s)
    (A B : Order α) (p : α → Bool) (hp : A.initial p ∨ B.initial p) (xs : List α) :
    s * (rows b p (group b s A B xs).ordinary + units p (group b s A B xs).residual) ≤
      (s+2) * units p xs := by
  let m := b*s*s
  let ys := A.sort xs
  let zs := B.sort (ys.drop m)
  let rest := zs.drop m
  let g := group b s A B xs
  have h₁ : units p (ys.take m) + units p (ys.drop m) = units p xs :=
    (units_split p m ys).trans (units_perm p (A.perm xs))
  have h₂ : units p (zs.take m) + units p rest = units p (ys.drop m) :=
    (units_split p m zs).trans (units_perm p (B.perm _))
  have h₃ : units p g.residual = units p (ys.take m) + units p (zs.take m) :=
    units_append p _ _
  have hsum : units p xs = units p rest + units p g.residual := by omega
  change s * (rows b p g.ordinary + units p g.residual) ≤ (s+2) * units p xs
  rw [hsum, Nat.mul_add, Nat.mul_add, Nat.add_mul s 2, Nat.add_mul s 2]
  by_cases hr : 0 < units p rest
  · have hres : m ≤ units p g.residual := by
      rcases hp with ha | hb'
      · have hall : units p (ys.take m) = m := front_take (ha xs) (by omega)
        omega
      · have hall : units p (zs.take m) = m := front_take (hb' _) hr
        omega
    have hstr := strips_rows A B p (strips_fuel hb hs rest)
    have hbound : s * rows b p g.ordinary ≤
        (s+1) * units p rest + s * (b*s) + s*b := by
      rcases hp with ha | hb'
      · exact Nat.le_trans (hstr.1 ha) (Nat.le_add_right _ _)
      · exact hstr.2 hb'
    have hsb : s*b ≤ m := by
      rw [Nat.mul_comm s b]
      simpa [m] using Nat.mul_le_mul_left (b*s) hs
    rw [Nat.succ_mul, Nat.mul_comm s (b*s)] at hbound
    omega
  · have hz : units p g.ordinary.flatten = 0 := by
      change units p (strips b s rest.length A B rest).flatten = 0
      rw [units_perm p (strips_perm A B (strips_fuel hb hs rest))]
      omega
    rw [rows_zero b hz, Nat.mul_zero]
    omega

end DSA.Box
