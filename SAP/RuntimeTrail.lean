/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTree

@[expose] public section

/-! # Single-path evaluation of trimming and insertion -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM


namespace Tree

/-- Preorder words on the two sides of the active subtree. -/
structure Trail where
  pre : Word
  post : Word
  offset : ℕ
  tree : Counter

namespace Trail
variable (s : Trail)

def down : Trail :=
  ⟨s.pre ++ [true],(right s.tree).encode ++ s.post,s.offset,left s.tree⟩

def up (ins : Bool) (h : ℕ) : Trail :=
  ⟨s.pre ++ (true :: if ins then (left s.tree).encode else [false]),
    s.post,s.offset+h,right s.tree⟩

def close : Trail := ⟨s.pre,s.post,s.offset,.empty⟩

def advance (ins : Bool) (t h : ℕ) : Trail :=
  if s.tree = .empty then s
  else if ¬ins = true ∧ s.offset+2*h ≤ t then s.close
  else if t < s.offset+h then s.down else s.up ins h

def word (ins : Bool) (t d : ℕ) : Word :=
  s.pre ++ (if ins then Counter.insert t s.offset d s.tree
            else Counter.trim t s.offset d s.tree).encode ++ s.post

theorem advance_word (ins : Bool) (t d : ℕ) :
    (s.advance ins t (2^d)).word ins t d = s.word ins t (d+1) := by
  obtain ⟨p,z,a,q⟩ := s
  cases q with
  | empty =>
    cases ins
    · simp [advance,word,Counter.trim_empty]
    · cases d <;> rfl
  | node l r =>
    cases ins
    · by_cases exp : a+2*2^d ≤ t
      · have ht : a+2^(d+1) ≤ t := by rw [pow_succ']; exact exp
        simp [advance,exp,close,word,Counter.trim_empty,Counter.trim_expired ht]
      · have ht : ¬ a+2^(d+1) ≤ t := by rw [pow_succ']; exact exp
        by_cases low : t < a+2^d
        · simp [advance,exp,low,down,word,left,right,Counter.trim,ht,
            Counter.trim_full low.le,Counter.encode]
        · simp [advance,exp,low,up,word,right,Counter.trim,ht,
            Counter.trim_expired (le_of_not_gt low),Counter.encode]
    · by_cases low : t < a+2^d
      · simp [advance,low,down,word,left,right,Counter.insert,Counter.encode]
      · simp [advance,low,up,word,left,right,Counter.insert,Counter.encode]

def width := s.pre.length+s.post.length+s.tree.encode.length

theorem advance_width (ins : Bool) (t h : ℕ) :
    (s.advance ins t h).width ≤ s.width := by
  obtain ⟨p,z,a,q⟩ := s
  cases q with
  | empty => simp [advance]
  | node l r =>
    have hl := Counter.length_encode l
    cases ins <;> simp only [advance] <;> split_ifs <;>
      simp [width,close,down,up,right,left,Counter.encode] <;> omega

theorem advance_offset (ins : Bool) (t h : ℕ) :
    (s.advance ins t h).offset ≤ s.offset+h := by
  unfold advance
  split_ifs <;> simp [close,down,up]

def path (ins : Bool) (t d : ℕ) (q : Counter) : ℕ → Trail
  | 0 => ⟨[],[],0,q⟩
  | i+1 => (path ins t d q i).advance ins t (2^(d-(i+1)))

theorem path_width (ins : Bool) (t d : ℕ) (q : Counter) (i : ℕ) :
    (path ins t d q i).width ≤ q.encode.length := by
  induction i with
  | zero => simp [path,width]
  | succ i ih => exact (advance_width _ _ _ _).trans ih

theorem path_offset (ins : Bool) (t d : ℕ) (q : Counter) (i : ℕ) :
    (path ins t d q i).offset ≤ i*2^d := by
  induction i with
  | zero => simp [path]
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (advance_offset _ _ _ _).trans (Nat.add_le_add ih
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem path_word (ins : Bool) (t d : ℕ) (q : Counter) {i : ℕ} (hi : i ≤ d) :
    (path ins t d q i).word ins t (d-i) =
      (if ins then Counter.insert t 0 d q else Counter.trim t 0 d q).encode := by
  induction i with
  | zero => simp [path,word]
  | succ i ih =>
    rw [path,advance_word,show d-(i+1)+1 = d-i by omega]
    exact ih (by omega)

end Trail
end Tree
end SAP.Runtime
