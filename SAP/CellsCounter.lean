/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-!
# Endpoint records

An occupied node stores a single token, without the endpoint which
generated it. At a leaf extra copies are recorded by a unary chain.
For a future slot, the endpoints of every token lie between the two
ends of its node interval. The two counts obtained by interpreting
all endpoints as early or late differ by at most the tree depth.
-/

namespace SAP.Cells

inductive Counter where
  | empty
  | node (left right : Counter)
  deriving DecidableEq

namespace Counter

def size : Counter → ℕ
  | .empty => 0
  | .node l r => 1 + size l + size r

/-- The represented slots at the root are [a,a+2^d). -/
def insert (e : ℕ) (a : ℕ) : ℕ → Counter → Counter
  | 0, q => .node q .empty
  | _+1, .empty => .node .empty .empty
  | d+1, .node l r =>
    if e < a+2^d then .node (insert e a d l) r else .node l (insert e (a+2^d) d r)

def trim (t : ℕ) (a : ℕ) : ℕ → Counter → Counter
  | 0, q => if a < t then .empty else q
  | _+1, .empty => .empty
  | d+1, .node l r =>
    if a+2^(d+1) ≤ t then .empty else .node (trim t a d l) (trim t (a+2^d) d r)

def late (t a d : ℕ) (q : Counter) : ℕ := (trim t a d q).size

def early (t a : ℕ) : ℕ → Counter → ℕ
  | 0,q => if a < t then 0 else q.size
  | _+1,.empty => 0
  | d+1,.node l r =>
    (if t ≤ a then 1 else 0) + early t a d l + early t (a+2^d) d r

variable {a d t u e : ℕ}

@[simp] theorem trim_empty (t a d : ℕ) : trim t a d .empty = .empty := by
  cases d <;> simp [trim]

@[simp] theorem late_empty (t a d : ℕ) : late t a d .empty = 0 := by simp [late,size]

@[simp] theorem early_empty (t a d : ℕ) : early t a d .empty = 0 := by
  cases d <;> simp [early,size]

theorem trim_full (h : t ≤ a) (d : ℕ) (q : Counter) : trim t a d q = q := by
  induction d generalizing a q with
  | zero => simp [trim,not_lt.mpr h]
  | succ d ih =>
    cases q with
    | empty => simp
    | node l r =>
      have hp := Nat.two_pow_pos (d+1)
      rw [trim,ite_eq_right (by omega),ih h,ih (h.trans (Nat.le_add_right _ _))]

theorem trim_expired (h : a+2^d ≤ t) (q : Counter) : trim t a d q = .empty := by
  cases d with
  | zero => simp [trim,show a < t by rw [pow_zero] at h; omega]
  | succ d => cases q <;> simp [trim,h]

theorem early_full (h : t ≤ a) (d : ℕ) (q : Counter) : early t a d q = q.size := by
  induction d generalizing a q with
  | zero => simp [early,not_lt.mpr h]
  | succ d ih =>
    cases q with
    | empty => simp [size]
    | node l r => rw [early,ite_eq_left h,ih h,ih (h.trans (Nat.le_add_right _ _)),size]

theorem early_expired (h : a+2^d ≤ t) (q : Counter) : early t a d q = 0 := by
  induction d generalizing a q with
  | zero => simp [early,show a < t by rw [pow_zero] at h; omega]
  | succ d ih =>
    cases q with
    | empty => simp
    | node l r =>
      have hp := Nat.two_pow_pos d
      rw [pow_succ] at h
      rw [early,ite_eq_right (by omega),ih (by omega),ih (by omega)]

/-- At most one node per internal level straddles the query slot. -/
theorem error (t a d : ℕ) (q : Counter) : late t a d q ≤ early t a d q + d := by
  unfold late
  induction d generalizing a q with
  | zero => simp only [trim,early]; split <;> simp [size]
  | succ d ih =>
    cases q with
    | empty => simp [size]
    | node l r =>
      rw [trim,early]
      split
      · simp [size]
      · rename_i h
        rw [size]
        rw [pow_succ] at h
        by_cases ht : t ≤ a+2^d
        · rw [trim_full ht,early_full ht]
          have := ih a l
          omega
        · rw [trim_expired (by omega),early_expired (by omega),size]
          have := ih (a+2^d) r
          omega

/-- Expiration can be delayed until the next queried slot. -/
theorem trim_trim (h : t ≤ u) (a d : ℕ) (q : Counter) :
    trim u a d (trim t a d q) = trim u a d q := by
  induction d generalizing a q with
  | zero =>
    rw [trim.eq_1 t]
    split
    · rename_i ht
      rw [trim_empty,trim,ite_eq_left (ht.trans_le h)]
    · rfl
  | succ d ih =>
    cases q with
    | empty => simp
    | node l r =>
      rw [trim.eq_3 t]
      split
      · rename_i hx
        rw [trim_empty,trim_expired (hx.trans h)]
      · rw [trim,trim,ih,ih]

theorem early_trim (h : t ≤ u) (a d : ℕ) (q : Counter) :
    early u a d (trim t a d q) = early u a d q := by
  induction d generalizing a q with
  | zero =>
    rw [trim]
    split
    · rename_i ht
      rw [early_empty,early,ite_eq_left (ht.trans_le h)]
    · rfl
  | succ d ih =>
    cases q with
    | empty => simp
    | node l r =>
      rw [trim]
      split
      · rename_i hx
        rw [early_empty,early_expired (hx.trans h)]
      · rw [early,early,ih,ih]

theorem size_insert (e a d : ℕ) (q : Counter) : (insert e a d q).size = q.size + 1 := by
  induction d generalizing a q with
  | zero => simp [insert,size,Nat.add_comm]
  | succ d ih =>
    cases q with
    | empty => rfl
    | node l r =>
      rw [insert]
      split <;> rw [size,ih,size] <;> omega

theorem early_insert (ha : a ≤ e) (he : e < a+2^d) (t : ℕ) (q : Counter) :
    early t a d (insert e a d q) ≤ early t a d q + if t ≤ e then 1 else 0 := by
  induction d generalizing a q with
  | zero =>
    rw [pow_zero] at he
    rw [early,early,size_insert]
    split_ifs <;> omega
  | succ d ih =>
    cases q with
    | empty =>
      simp only [insert,early_empty,early]
      split_ifs <;> omega
    | node l r =>
      rw [insert]
      split
      · rename_i h
        have hl := ih ha h l
        rw [early,early.eq_3 t a d l r]
        omega
      · rename_i h
        rw [pow_succ] at he
        have hr := ih (a := a+2^d) (by omega) (by omega) r
        rw [early,early.eq_3 t a d l r]
        omega

theorem late_insert (ha : a ≤ e) (he : e < a+2^d) (t : ℕ) (q : Counter) :
    late t a d q + (if t ≤ e then 1 else 0) ≤ late t a d (insert e a d q) := by
  unfold late
  induction d generalizing a q with
  | zero =>
    rw [pow_zero] at he
    simp only [trim]
    split_ifs <;> simp only [size_insert,size] <;> omega
  | succ d ih =>
    by_cases h : a+2^(d+1) ≤ t
    · rw [trim_expired h,trim_expired h,ite_eq_right (by omega),Nat.add_zero]
    cases q with
    | empty =>
      simp only [trim_empty,insert,trim,ite_eq_right h,size]
      split <;> omega
    | node l r =>
      simp only [insert,trim.eq_3 t a d l r,ite_eq_right h,size]
      by_cases h' : e < a+2^d
      · have hl := ih ha h' l
        rw [ite_eq_left h',trim,ite_eq_right h,size]
        omega
      · rw [ite_eq_right h',trim,ite_eq_right h,size]
        rw [pow_succ] at he
        have hr := ih (a := a+2^d) (by omega) (by omega) r
        omega

theorem trim_insert (ha : a ≤ e) (he : e < a+2^d) (ht : t ≤ e) (q : Counter) :
    trim t a d (insert e a d q) = insert e a d (trim t a d q) := by
  induction d generalizing a q with
  | zero =>
    rw [pow_zero] at he
    simp [trim,show ¬ a < t by omega]
  | succ d ih =>
    have h : ¬ a+2^(d+1) ≤ t := by omega
    cases q with
    | empty => simp [trim,insert,h]
    | node l r =>
      by_cases h' : e < a+2^d
      · simp only [trim,insert,ite_eq_right h,ite_eq_left h',ih ha h']
      · rw [pow_succ] at he
        have hr := ih (a := a+2^d) (by omega) (by omega) r
        simp only [trim,insert,ite_eq_right h,ite_eq_right h',hr]

end Counter
end SAP.Cells
