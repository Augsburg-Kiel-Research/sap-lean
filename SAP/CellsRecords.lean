/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsCounter

@[expose] public section

/-!
# Sweep invariant and number of possible token records

The function used in the proof counts live tokens at each future slot. It need
never be stored. Only the compressed tree and the greatest endpoint
of all assignments, even assignments with zero tokens, are used.
-/

namespace SAP.Cells.Counter

structure Correct (d t : ℕ) (q : Counter) (live : ℕ → ℕ) : Prop where
  clean : trim t 0 d q = q
  below : ∀ u, t ≤ u → early u 0 d q ≤ live u
  above : ∀ u, t ≤ u → live u ≤ late u 0 d q

variable {d t e u : ℕ} {q : Counter} {live : ℕ → ℕ}

theorem correct_empty (d t : ℕ) : Correct d t .empty (fun _ => 0) :=
  ⟨trim_empty _ _ _,fun _ _ => (early_empty ..).le,fun _ _ => (late_empty ..).symm.le⟩

theorem Correct.expire (h : Correct d t q live) (ht : t ≤ u) :
    Correct d u (trim u 0 d q) live := by
  refine ⟨trim_trim le_rfl _ _ _,?_,?_⟩
  · intro v hv
    rw [early_trim hv]
    exact h.below v (ht.trans hv)
  · intro v hv
    rw [late,trim_trim hv]
    exact h.above v (ht.trans hv)

theorem Correct.one (h : Correct d t q live) (ht : t ≤ e) (he : e < 2^d) :
    Correct d t (insert e 0 d q) (fun u => live u + if u ≤ e then 1 else 0) := by
  have he' : e < 0+2^d := by simpa
  refine ⟨?_,fun u hu => (early_insert (Nat.zero_le _) he' u q).trans
    (Nat.add_le_add_right (h.below u hu) _),fun u hu =>
      (Nat.add_le_add_right (h.above u hu) _).trans (late_insert (Nat.zero_le _) he' u q)⟩
  rw [trim_insert (Nat.zero_le _) he' ht,h.clean]

def addTokens (d e : ℕ) (q : Counter) : ℕ → Counter
  | 0 => q
  | n+1 => insert e 0 d (addTokens d e q n)

theorem addTokens_size (d e : ℕ) (q : Counter) (n : ℕ) :
    (addTokens d e q n).size = q.size + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addTokens,size_insert,ih,Nat.add_assoc]

theorem Correct.add (h : Correct d t q live) (ht : t ≤ e) (he : e < 2^d) (n : ℕ) :
    Correct d t (addTokens d e q n) (fun u => live u + if u ≤ e then n else 0) := by
  induction n with
  | zero => simpa [addTokens] using h
  | succ n ih =>
    have hh := ih.one ht he
    have eq : (fun u => live u + (if u ≤ e then n else 0) + if u ≤ e then 1 else 0) =
        (fun u => live u + if u ≤ e then n+1 else 0) := by
      funext u
      split <;> omega
    rw [eq] at hh
    exact hh

theorem Correct.count (h : Correct d t q live) : live t ≤ q.size ∧ q.size ≤ live t+d := by
  have he : late t 0 d q = q.size := by rw [late,h.clean]
  exact ⟨(h.above t le_rfl).trans_eq he,he.symm.le.trans
    ((error t 0 d q).trans (Nat.add_le_add_right (h.below t le_rfl) _))⟩

theorem Correct.accept {η L : ℚ} (h : Correct d t q live) (hd : (d:ℚ) ≤ η*L)
    (hl : (live t:ℚ) ≤ (1-5*η)*L) : (q.size:ℚ) ≤ (1-4*η)*L := by
  have he : (q.size:ℚ) ≤ live t+d := by exact_mod_cast h.count.2
  linarith

theorem Correct.safe {η L : ℚ} (h : Correct d t q live)
    (hq : (q.size:ℚ) ≤ (1-4*η)*L) : (live t:ℚ) ≤ (1-4*η)*L :=
  (show (live t:ℚ) ≤ q.size by exact_mod_cast h.count.1).trans hq

/-- Preorder coding, including one marker for each empty child. -/
def encode : Counter → List Bool
  | .empty => [false]
  | .node l r => true :: (encode l ++ encode r)

theorem length_encode (q : Counter) : q.encode.length = 2*q.size+1 := by
  induction q with
  | empty => rfl
  | node l r hl hr => simp only [encode,List.length_cons,List.length_append,hl,hr,size]; omega

theorem prefix_free (q r : Counter) (a b : List Bool) (h : q.encode ++ a = r.encode ++ b) :
    q = r ∧ a = b := by
  induction q generalizing r a b with
  | empty => cases r <;> simp [encode] at h ⊢; exact h
  | node l w il ir =>
    cases r with
    | empty => simp [encode] at h
    | node l' r' =>
      simp only [encode,List.cons_append,List.cons.injEq,List.append_assoc,true_and] at h
      obtain ⟨rfl,hh⟩ := il _ _ _ h
      obtain ⟨rfl,rfl⟩ := ir _ _ _ hh
      exact ⟨rfl,rfl⟩

def code (n : ℕ) (q : Counter) : Fin (2*n+1) → Bool :=
  fun i => q.encode[i.val]?.getD false

theorem code_injective {n : ℕ} {p q : Counter} (hp : p.size ≤ n) (hq : q.size ≤ n)
    (h : code n p = code n q) : p = q := by
  let pad (x : Counter) := List.replicate (2*n+1 - x.encode.length) false
  have len (x : Counter) (hx : x.size ≤ n) : (x.encode ++ pad x).length = 2*n+1 := by
    simp only [pad,List.length_append,List.length_replicate,length_encode]
    omega
  have get (x : Counter) (i : ℕ) (hi : i < (x.encode ++ pad x).length) :
      (x.encode ++ pad x)[i] = x.encode[i]?.getD false := by
    by_cases hlt : i < x.encode.length
    · simp [List.getElem_append_left hlt,List.getElem?_eq_getElem hlt]
    · rw [List.getElem_append_right (le_of_not_gt hlt)]
      simp [pad,List.getElem?_eq_none (le_of_not_gt hlt)]
  apply (prefix_free p q (pad p) (pad q) _).1
  apply List.ext_getElem ((len p hp).trans (len q hq).symm)
  intro i hi hj
  rw [get p i hi,get q i hj]
  rw [len p hp] at hi
  exact congrFun h ⟨i,hi⟩

theorem cardinal {n : ℕ} (s : Finset Counter) (hs : ∀ q ∈ s, q.size ≤ n) :
    s.card ≤ 2^(2*n+1) := by
  have h := Finset.card_le_card_of_injOn (code n) (t := Finset.univ)
    (s := s) (fun _ _ => Finset.mem_univ _)
    (fun p hp q hq he => code_injective (hs p hp) (hs q hq) he)
  simpa [Fintype.card_fun] using h

end SAP.Cells.Counter

namespace SAP.Cells

/-- Slot indices start at zero. The end stored here is exclusive. -/
structure RecordState where
  tree : Counter
  stop : ℕ
  deriving DecidableEq

namespace RecordState

def empty : RecordState := ⟨.empty,0⟩

def expire (d t : ℕ) (s : RecordState) : RecordState := ⟨s.tree.trim t 0 d,s.stop⟩

def accept (d e n : ℕ) (s : RecordState) : RecordState :=
  ⟨s.tree.addTokens d e n,max s.stop (e+1)⟩

structure Valid (d t m : ℕ) (s : RecordState) (live : ℕ → ℕ) (used : ℕ → Prop) : Prop where
  count : Counter.Correct d t s.tree live
  endpoint : s.stop ≤ m
  exact_use : ∀ u, t ≤ u → (u < s.stop ↔ used u)

variable {d t e u m : ℕ} {s : RecordState} {live : ℕ → ℕ} {used : ℕ → Prop}

theorem start (d t m : ℕ) : Valid d t m empty (fun _ => 0) (fun _ => False) :=
  ⟨Counter.correct_empty _ _,Nat.zero_le _,fun _ _ => by simp [empty]⟩

theorem Valid.expire (h : Valid d t m s live used) (ht : t ≤ u) :
    Valid d u m (s.expire d u) live used :=
  ⟨h.count.expire ht,h.endpoint,fun v hv => h.exact_use v (ht.trans hv)⟩

theorem Valid.accept (h : Valid d t m s live used) (ht : t ≤ e) (he : e < m)
    (hm : m ≤ 2^d) (n : ℕ) :
    Valid d t m (s.accept d e n) (fun u => live u + if u ≤ e then n else 0)
      (fun u => used u ∨ u ≤ e) := by
  refine ⟨h.count.add ht (he.trans_le hm) n,max_le h.endpoint he,?_⟩
  intro u hu
  rw [RecordState.accept]
  simp only [lt_max_iff,h.exact_use u hu,Nat.lt_succ_iff]

/-- Every assignment, including one rounded to zero tokens, locks the
cell until the end of its lifetime. -/
theorem locks (s : RecordState) (d e n : ℕ) : e < (s.accept d e n).stop :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_right _ _)

def code (n m : ℕ) (s : RecordState) : (Fin (2*n+1) → Bool) × Fin (m+1) :=
  (Counter.code n s.tree,⟨min s.stop m,Nat.lt_succ_of_le (min_le_right _ _)⟩)

theorem code_injective {n : ℕ} {p q : RecordState}
    (hp : p.tree.size ≤ n ∧ p.stop ≤ m) (hq : q.tree.size ≤ n ∧ q.stop ≤ m)
    (h : code n m p = code n m q) : p = q := by
  have he := Counter.code_injective hp.1 hq.1 (congrArg Prod.fst h)
  have he' : p.stop = q.stop := by
    simpa [code,min_eq_left hp.2,min_eq_left hq.2] using
      congrArg (fun r => r.2.val) h
  cases p
  cases q
  exact congrArg₂ RecordState.mk he he'

theorem cardinal {κ : Type} [Fintype κ] [DecidableEq κ] (n m : ℕ)
    (S : Finset (κ → RecordState))
    (hS : ∀ s ∈ S, ∀ c, (s c).tree.size ≤ n ∧ (s c).stop ≤ m) :
    S.card ≤ (2^(2*n+1) * (m+1)) ^ Fintype.card κ := by
  let f := fun (s : κ → RecordState) (c : κ) => code n m (s c)
  have h := Finset.card_le_card_of_injOn f (t := Finset.univ)
    (s := S) (fun _ _ => Finset.mem_univ _)
    (fun p hp q hq he => funext fun c => code_injective (hS p hp c) (hS q hq c) (congrFun he c))
  simpa [Fintype.card_fun] using h

/-- With logarithmic token scale this is a polynomial for fixed
accuracy and a fixed number of cells. -/
theorem polynomial {κ : Type} [Fintype κ] [DecidableEq κ] {n m P b d : ℕ}
    (hn : n ≤ b*d) (hd : 2^d ≤ 2*P) (hm : m ≤ P)
    (S : Finset (κ → RecordState))
    (hS : ∀ s ∈ S, ∀ c, (s c).tree.size ≤ n ∧ (s c).stop ≤ m) :
    S.card ≤ ((2*P)^(2*b) * 2 * (P+1)) ^ Fintype.card κ := by
  apply (cardinal n m S hS).trans
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul _ (Nat.add_le_add_right hm _)
  rw [pow_succ]
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.pow_le_pow_left hd (2*b))
  rw [← pow_mul, Nat.mul_comm d, Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)

end RecordState
end SAP.Cells
