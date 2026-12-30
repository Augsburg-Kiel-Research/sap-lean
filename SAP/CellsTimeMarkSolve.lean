/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMarkNet
public import SAP.CostSolve

@[expose] public section

/-! The complete disjoint-mark solver returns the announced sequence and the packing of the cell tasks. -/
namespace SAP.Runtime
open Cells


variable {S : Type}


variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MarkSheet S}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).J}
    {s t : ∀ x, Option (P x).J} {a : ∀ x, (P x).Arc}
    {c : ∀ x, Fin (P x).k}

structure HasMarkResult (e : Ω → R) (P : Ω → MarkSheet S)
    (b : ∀ x, Marks.Result (P x).D.Label (P x).J (P x).k) : Prop where
  marks : Scan e (fun x => (b x).marks) (fun x => (P x).name)
  selection : HasAnswer e (fun x => (P x).D)
    (fun x => ⟨assigned (b x).cell,(b x).addr⟩)

theorem HasMarks.solve [DecidableEq S] (h : HasMarks e P) (bounds : ∀ x, (P x).B.Bounds)
    (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasMarkResult e P (fun x => (P x).M.solve (P x).B (bounds x) η hp hu) := by
  let z := fun x => (P x).net.N.solve (P x).B (bounds x) η hp hu
  have hh : HasSolution e (fun x => (P x).net) z :=
    h.net.solve (m := fun x => (P x).m) (B := fun x => (P x).B) h.board bounds η hp hu
  have hr : HasRoute e (fun x => (P x).net) (fun x => (z x).route) := hh.fst
  exact ⟨MarkSheet.selected (P := P) hr,hh.snd.snd⟩

end SAP.Runtime
