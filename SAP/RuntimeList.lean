/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeArithmetic

@[expose] public section

/-! # Encoded lists and tables -/
namespace SAP.Runtime.Runs
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {l m : Ω → List A} {a : Ω → A} {n : Ω → ℕ}

theorem count (h : Runs e l) : Runs e (fun x => (l x).length) :=
  h.call (length_list code)

theorem headD (h : Runs e l) (k : Runs e a) : Runs e (fun x => (l x).headD (a x)) :=
  (h.pair k).call (listHeadDWithInput (ComputableInPolyTime.fst code code)
    (ComputableInPolyTime.snd code code))

theorem tail (h : Runs e l) : Runs e (fun x => (l x).tail) :=
  h.call (listTail code)

theorem reverse (h : Runs e l) : Runs e (fun x => (l x).reverse) :=
  h.call (listReverse code)

theorem append (h : Runs e l) (k : Runs e m) : Runs e (fun x => l x ++ m x) :=
  (h.pair k).call (listAppend code)

theorem cons (h : Runs e a) (k : Runs e l) : Runs e (fun x => a x :: l x) :=
  (h.pair k).call (ComputableInPolyTime.cons code)

theorem single (h : Runs e a) : Runs e (fun x => [a x]) := h.cons (.const [])

theorem replicate (h : Runs e n) (k : Runs e a) :
    Runs e (fun x => List.replicate (n x) (a x)) :=
  (h.pair k).call (ComputableInPolyTime.replicate (ComputableInPolyTime.fst code code)
    (ComputableInPolyTime.snd code code))

theorem join {L : Ω → List (List A)} (h : Runs e L) :
    Runs e (fun x => (L x).flatten) := h.call (flatten code)

theorem zipIdx (h : Runs e l) : Runs e (fun x => (l x).zipIdx) :=
  h.call (ComputableInPolyTime.zipIdx code)

theorem zip {u : Ω → List B} (h : Runs e l) (k : Runs e u) :
    Runs e (fun x => (l x).zip (u x)) := (h.pair k).call (ComputableInPolyTime.zip code code)

theorem member [DecidableEq A] (h : Runs e l) (k : Runs e a) :
    Runs e (fun x => decide (a x ∈ l x)) :=
  (h.pair k).call (decide_mem (ComputableInPolyTime.fst code code)
    (ComputableInPolyTime.snd code code))

theorem drop (h : Runs e l) (k : Runs e n) :
    Runs e (fun x => (l x).drop (n x)) :=
  (h.pair k).call (listDropWithInput (ComputableInPolyTime.fst (encList code) encUnary)
    (ComputableInPolyTime.snd (encList code) encUnary))

theorem take (h : Runs e l) (k : Runs e n) :
    Runs e (fun x => (l x).take (n x)) :=
  (h.pair k).call (listTakeWithInput (ComputableInPolyTime.fst (encList code) encUnary)
    (ComputableInPolyTime.snd (encList code) encUnary))

theorem atIndex (h : Runs e l) (k : Runs e n) : Runs e (fun x => (l x)[n x]?) :=
  (h.pair k).call (listGetElem?_binary_with (ComputableInPolyTime.fst (encList code) encUnary)
    (unary_to_binary.comp (ComputableInPolyTime.snd (encList code) encUnary)))

theorem lookup [BEq A] [LawfulBEq A] {v : Ω → List (A × B)} (h : Runs e v)
    (k : Runs e a) : Runs e (fun x => (v x).lookup (a x)) :=
  (k.pair h).call (listLookup code code)

theorem getD {v : Ω → Option A} (h : Runs e v) (k : Runs e a) :
    Runs e (fun x => (v x).getD (a x)) :=
  (h.pair k).call (optionGetD code)

theorem get (h : Runs e l) (k : Runs e n) (ok : ∀ x, n x < (l x).length) [Inhabited A] :
    Runs e (fun x => (l x)[n x]'(ok x)) :=
  ((h.atIndex k).getD (.const default)).congr fun x => by simp [ok]

theorem dedup [DecidableEq A] (h : Runs e l) :
    Runs e (fun x => (l x).dedup) :=
  h.call (ComputableInPolyTime.dedup .id')

theorem mapConst {ι : Type*} (xs : List ι) {f : Ω → ι → B}
    (h : ∀ i ∈ xs, Runs e (fun x => f x i)) : Runs e (fun x => xs.map (f x)) := by
  induction xs with
  | nil => exact .const []
  | cons i xs ih =>
    exact (h i List.mem_cons_self).cons (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem flatMapConst {ι : Type*} (xs : List ι) {f : Ω → ι → List B}
    (h : ∀ i ∈ xs, Runs e (fun x => f x i)) : Runs e (fun x => xs.flatMap (f x)) :=
  (mapConst xs h).join.congr fun x => by rw [List.flatMap_def]

end SAP.Runtime.Runs
