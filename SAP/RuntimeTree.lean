/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeParse
public import SAP.RuntimeWords

@[expose] public section

/-! # Reading and updating preorder counter trees -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {n : Ω → ℕ} {a : Ω → ℕ → A}


namespace Tree

def key : Counter ↪ Word where
  toFun := Counter.encode
  inj' := by
    intro q r h
    exact (Counter.prefix_free q r [] [] (by simp [h])).1

def left : Counter → Counter
  | .empty => .empty
  | .node l _ => l

def right : Counter → Counter
  | .empty => .empty
  | .node _ r => r

theorem split (q : Counter) :
    parsed q.encode.length q.encode.tail = ((left q).encode,(right q).encode.take
      (if q = .empty then 0 else (right q).encode.length)) := by
  cases q with
  | empty => rfl
  | node l r =>
    have hk : l.size ≤ (Counter.node l r).encode.length := by
      rw [Counter.length_encode,Counter.size]
      omega
    unfold parsed
    rw [show (Counter.node l r).encode.tail = l.encode ++ r.encode by rfl,
      Counter.parse_encode hk]
    simp [left,right]

end Tree

abbrev HasTree (e : Ω → R) (q : Ω → Counter) := Runs e (fun x => (q x).encode)

variable {q : Ω → Counter}

theorem HasTree.empty : HasTree e (fun _ => .empty) := Runs.const [false]

theorem HasTree.isEmpty (h : HasTree e q) :
    Runs e (fun x => decide (q x = .empty)) :=
  (h.equal (.const [false])).congr fun x => by
    cases q x <;> simp [Counter.encode]

theorem HasTree.size (h : HasTree e q) :
    Runs e (fun x => (q x).size) :=
  ((h.count.subN (.const 1)).divN (.const 2)).congr fun _ => by
    simp [Counter.length_encode]

theorem HasTree.left (h : HasTree e q) :
    HasTree e (fun x => Tree.left (q x)) :=
  (h.count.parsed h.tail).fst.congr fun x => congrArg Prod.fst (Tree.split (q x))

theorem HasTree.right (h : HasTree e q) :
    HasTree e (fun x => Tree.right (q x)) := by
  apply (h.isEmpty.branch (.const [false]) (h.count.parsed h.tail).snd).congr
  intro x
  simp only [Tree.split]
  cases q x <;> simp [Tree.right,Counter.encode]

theorem HasTree.node {r : Ω → Counter} (h : HasTree e q) (k : HasTree e r) :
    HasTree e (fun x => .node (q x) (r x)) :=
  (Runs.const true).cons (h.append k)

end SAP.Runtime
