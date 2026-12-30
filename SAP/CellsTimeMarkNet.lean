/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMarkInfo

@[expose] public section

/-! Compiling the disjoint-interval data into an additive network with Boolean permissions. -/
namespace SAP.Runtime
open Cells


variable {S : Type}


variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MarkSheet S}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).J}
    {s t : ∀ x, Option (P x).J} {a : ∀ x, (P x).Arc}
    {c : ∀ x, Fin (P x).k}

theorem HasMarks.vertices (h : HasMarks e P) :
    Scan e (fun x => (P x).net.N.vertices) (fun x => (P x).net.key) := by
  apply Scan.cons _ (i := fun _ => none) (.const [])
  apply Scan.mapTo h.marks
  exact (Runs.item _ _ _).single

theorem HasMarks.limits (h : HasMarks e P) (ha : HasMarkArc e P a) :
    HasColumns e (fun x => (P x).M.limit (a x)) := by
  let r := read (fun x => List.finRange (P x).k) e (fun _ i => i.val)
  have hc : HasMarks r (fun u => P u.w) := h.capture
  have he : HasMarkArc r (fun u => P u.w) (fun u => a u.w) := ha.capture
  apply h.board.cols.columns
  exact hc.limit (c := fun u => u.item) he (Runs.item _ _ _)

theorem HasMarks.permissions (h : HasMarks e P) (ha : HasMarkArc e P a) :
    HasColumns e (fun x => (P x).M.allow (a x)) := by
  let r := read (fun x => List.finRange (P x).k) e (fun _ i => i.val)
  have hc : HasMarks r (fun u => P u.w) := h.capture
  have he : HasMarkArc r (fun u => P u.w) (fun u => a u.w) := ha.capture
  apply h.board.cols.columns
  exact hc.allow (c := fun u => u.item) he (Runs.item _ _ _)

theorem HasMarks.net (h : HasMarks e P) : HasNet e (fun x => (P x).net) := by
  refine ⟨h.board.data,.const [],h.vertices,?_,?_⟩
  · intro Γ T _ p r k i s hi hs
    exact (h.base p k).choices (i := i) (s := s) hi hs
  · intro Γ T _ p r k a ha
    have hu := h.base p k
    have he : HasMarkArc r (fun x => P (p x)) a := ha
    exact ⟨he.after,hu.pay he,hu.limits he,hu.permissions he⟩

theorem MarkSheet.selected {es : ∀ x, List (P x).Arc}
    (h : HasRoute e (fun x => (P x).net) es) :
    Scan e (fun x => Marks.selected (es x)) (fun x => (P x).name) := by
  let r := read es e (fun x => (P x).edge)
  have ha : HasMarkArc r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  exact Scan.options h (fun _ => Marks.Arc.add) ha.add

end SAP.Runtime
