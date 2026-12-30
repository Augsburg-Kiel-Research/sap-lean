/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeInput

@[expose] public section

/-! # Nested finite menus and bounds for their encoded lengths -/
namespace SAP.Runtime
open Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I J : Ω → Type} {e : Ω → R} {l : ∀ x, List (I x)} {a : ∀ x, I x → A}

theorem bits_pair (x : A) (y : B) : bits (x,y) = 2*bits x + 1 + bits y :=
  length_encProd code code (x,y)

theorem bits_nat (n : ℕ) : bits n = n := by
  change (encUnary n).length = n
  simp [encUnary_apply]

theorem bits_mem {l : List A} {x : A} (h : x ∈ l) : bits x ≤ bits l :=
  length_le_encList_of_mem code h

theorem bits_list {l : List A} {n b : ℕ} (h : l.length ≤ n)
    (k : ∀ a ∈ l, bits a ≤ b) : bits l ≤ n * (2*b+1) :=
  length_encList_le_mul code h k

theorem bits_map {ι : Type} {l : List ι} {f : ι → A} {n b : ℕ}
    (h : l.length ≤ n) (k : ∀ i ∈ l, bits (f i) ≤ b) :
    bits (l.map f) ≤ n * (2*b+1) := by
  apply bits_list (by simpa using h)
  simpa using k

theorem bits_subset {l u : List A} (hl : u.length ≤ l.length)
    (hm : u ⊆ l) : bits u ≤ l.length * (2*bits l+1) :=
  bits_list hl (fun _ hx => bits_mem (hm hx))

namespace Runs

theorem select {u : Ω → List A} (h : Runs e u) (f : Ω → A → B)
    (k : Runs (read u e (fun _ i => i)) (fun v => f v.w v.item)) :
    Runs e (fun x => (u x).map (f x)) :=
  Scan.map h.records f k

theorem selectMany {u : Ω → List A} (h : Runs e u) (f : Ω → A → List B)
    (k : Runs (read u e (fun _ i => i)) (fun v => f v.w v.item)) :
    Runs e (fun x => (u x).flatMap (f x)) :=
  Scan.flatMap h.records f k

theorem keep {u : Ω → List A} (h : Runs e u) (p : Ω → A → Bool)
    (k : Runs (read u e (fun _ i => i)) (fun v => p v.w v.item)) :
    Runs e (fun x => (u x).filter (p x)) :=
  (Scan.filter h.records p k).congr fun _ => List.map_id _

theorem slot {u : Ω → List A} :
    Runs (read u e (fun _ i => i)) (fun v => v.item) :=
  item _ _ _

theorem before {s : ∀ x, List (I x) → B} :
    Runs (stepInput l e a s) (fun u => s u.w u.seen) := (input _).fst.snd

theorem current {s : ∀ x, List (I x) → B} :
    Runs (stepInput l e a s) (fun u => a u.w u.item) := (input _).snd

theorem prior {C : Type} [Code C] {v : Ω → C} (h : Runs e v)
    {s : ∀ x, List (I x) → B} : Runs (stepInput l e a s) (fun u => v u.w) :=
  h.base (p := Tick.w) (input _).fst.fst

end Runs

namespace Scan

theorem mapTo (h : Scan e l a) (f : ∀ x, I x → J x) (g : ∀ x, J x → B)
    (k : Runs (read l e a) (fun u => g u.w (f u.w u.item))) :
    Scan e (fun x => (l x).map (f x)) g :=
  (h.map (fun x i => g x (f x i)) k).congr fun _ => by rw [List.map_map]; rfl

theorem bind (h : Scan e l a) (f : ∀ x, I x → List (J x)) (g : ∀ x, J x → B)
    (k : Scan (read l e a) (fun u => f u.w u.item) (fun u => g u.w)) :
    Scan e (fun x => (l x).flatMap (f x)) g :=
  (h.flatMap (fun x i => (f x i).map (g x)) k).congr fun _ => by rw [List.map_flatMap]

theorem any (h : Scan e l a) (p : ∀ x, I x → Bool)
    (k : Runs (read l e a) (fun u => p u.w u.item)) :
    Runs e (fun x => (l x).any (p x)) := by
  apply (h.all (fun x i => !p x i) k.negBool).negBool.congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem take (h : Scan e l a) {n : Ω → ℕ} (hn : Runs e n) :
    Scan e (fun x => (l x).take (n x)) a :=
  (Runs.take h hn).congr fun _ => by rw [List.map_take]

theorem drop (h : Scan e l a) {n : Ω → ℕ} (hn : Runs e n) :
    Scan e (fun x => (l x).drop (n x)) a :=
  (Runs.drop h hn).congr fun _ => by rw [List.map_drop]

theorem cons (h : Scan e l a) {i : ∀ x, I x} (k : Runs e (fun x => a x (i x))) :
    Scan e (fun x => i x :: l x) a := k.cons h

theorem mem [∀ x, DecidableEq (I x)] [DecidableEq A] (h : Scan e l a)
    (inj : ∀ x, Function.Injective (a x)) {i : ∀ x, I x} (k : Runs e (fun x => a x (i x))) :
    Runs e (fun x => decide (i x ∈ l x)) :=
  (Runs.member h k).congr fun x => by simp [(inj x).eq_iff]

end Scan
end SAP.Runtime
