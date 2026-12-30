/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeOpen
public import SAP.CellsTimeVerify

@[expose] public section

/-! A fold over disjoint packings only copies addresses from its arguments, bounding all intermediate records. -/
namespace SAP.Runtime
open Cells


open Tiny Turing.MultiTapeTM

namespace Source
variable (D : Source)

theorem addr_bits (a : Answer D.Label) (i : D.Label) :
    bits (a.addr i) ≤ bits (D.answer a) := by
  have hh : bits (decide (i ∈ a.tasks),a.addr i) ≤ bits (D.answer a) :=
    bits_mem (List.mem_map_of_mem (D.all i))
  rw [bits_pair] at hh
  exact (Nat.le_add_left _ _).trans hh

theorem answer_bits (a : Answer D.Label) (b : ℕ) (h : ∀ i, bits (a.addr i) ≤ b) :
    bits (D.answer a) ≤ D.ids.length * (2*(3+b)+1) := by
  apply bits_map le_rfl
  intro i _
  rw [bits_pair]
  exact Nat.add_le_add (by cases decide (i ∈ a.tasks) <;> exact le_rfl) (h i)

theorem stack_bits (l : List (Answer D.Label)) (a : Answer D.Label) (b : ℕ)
    (hl : ∀ y ∈ l, bits (D.answer y) ≤ b) (ha : bits (D.answer a) ≤ b) :
    ∀ i, bits ((l.foldr Layer.join a).addr i) ≤ b := by
  induction l with
  | nil => exact fun i => (D.addr_bits a i).trans ha
  | cons y l ih =>
    intro i
    rw [List.foldr_cons]
    simp only [Layer.join,Cells.combine]
    split
    · exact (D.addr_bits _ _).trans (hl _ List.mem_cons_self)
    · exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) i

end Source

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (Answer (D x).Label)} {a : ∀ x, Answer (D x).Label}

theorem HasAnswers.stack (h : HasAnswers e D l) (hd : HasInput e D) (ha : HasAnswer e D a) :
    HasAnswer e D (fun x => (l x).foldr Layer.join (a x)) := by
  let L := fun x => (l x).reverse
  let state := fun x (v : List (Answer (D x).Label)) =>
    (D x).answer (v.reverse.foldr Layer.join (a x))
  let r := stepInput L e (fun x => (D x).answer) state
  have step : Runs r (fun t => state t.w (t.seen ++ [t.item])) := by
    have old : HasAnswer r (fun t => D t.w)
        (fun t => t.seen.reverse.foldr Layer.join (a t.w)) := (Runs.input r).fst.snd
    have cur : HasAnswer r (fun t => D t.w) (fun t => t.item) := (Runs.input r).snd
    apply (cur.combine old (hd.prior (s := state))).congr
    intro t
    simp [state,Layer.join]
  have size := hd.num.bound.mul (((PolyBounded.const 2).mul
    ((PolyBounded.const 3).add (h.size.add ha.size))).add (.const 1))
  refine (Scan.fold (Scan.reverse h) state ha step size ?_).congr ?_
  · intro x u hu
    apply (D x).answer_bits
    apply (D x).stack_bits _ _ _ _ (Nat.le_add_left _ _)
    intro y hy
    have hm : y ∈ l x := List.mem_reverse.mp (hu.subset (List.mem_reverse.mp hy))
    exact (bits_mem (List.mem_map_of_mem hm (f := (D x).answer))).trans (Nat.le_add_right _ _)
  · intro x
    simp [state]

end SAP.Runtime
namespace SAP.Tiny.Layer

theorem join_assoc {ι : Type} [DecidableEq ι] (a b c : Answer ι) :
    join (join a b) c = join a (join b c) := by
  unfold join Cells.combine
  simp only [Answer.mk.injEq,Finset.union_assoc,true_and]
  funext i
  by_cases hi : i ∈ a.tasks <;> simp [hi]

end SAP.Tiny.Layer
