/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowEdges
public import SAP.QuantitativeTimeFlowSolve

@[expose] public section

/-! Decoding the marked path and its explicit rows. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Path.Sweep
set_option synthInstance.maxSize 8192
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder
variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}
set_option maxHeartbeats 180000

abbrev problem (D : Ω → Source) (T : ∀ x, Schedule (D x).X (m x))
    (k : ∀ x, (D x).Label → Bool) (u : ∀ x, Finset (Choice (D x))) (r : Ω → Finset ℚ) :=
  fun x => flow (D := D x) (T x) (k x) (u x) (r x)

theorem flowOutput (hd : HasInput e D) {a : ∀ x, (problem D T k u r x).Sol}
    (ha : HasSol e (problem D T k u r) a) :
    HasAnswer e D (fun x => Path.Sweep.output (T := T x) (ok := k x) (items := u x) (levels := r x) (a x)) := by
  let F := problem D T k u r
  have hh : HasNodes e F (fun x => (a x).route) := ha.fst
  have hs : HasSet e (fun x => (F x).key) (fun x => (a x).route.toFinset) := Scan.toSet hh
  have hh' := HasSet.image (b := fun x => vector (D x)) hs (fun x i => i.val) HasSet.item
  have ht : Edges e D (fun x => Path.Sweep.project (T := T x) (ok := k x)
      (items := u x) (levels := r x) (a x).route) := by
    apply hh'.congr
    intro x
    apply congrArg (pack _)
    ext i
    simp only [Path.Sweep.project,mem_image,List.mem_toFinset]
    constructor <;> rintro ⟨j,hj,rfl⟩ <;> exact ⟨j,hj,rfl⟩
  have hb : HasAnswer e D (fun x => (a x).body) := ha.snd
  exact join hd (ht.explicit hd) hb

end Low

end SAP.Runtime
