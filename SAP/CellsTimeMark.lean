/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMaybe
public import SAP.CostBoard
public import SAP.CostNet
public import SAP.CellsMarksOutput

@[expose] public section

/-! A representation of mark networks. A mark supplies an actual label, an admissibility test and a table of cell permissions. -/
namespace SAP.Runtime
open Cells


variable {S : Type}


structure MarkSheet (S : Type) where
  D : Source
  m : ℕ
  k : ℕ
  B : Board D.X m k
  J : Type
  [dec : DecidableEq J]
  name : J ↪ S
  M : Marks B.T J k

attribute [instance] MarkSheet.dec
abbrev MarkEdge (S : Type) := Job × List S × List S

namespace MarkSheet
variable (P : MarkSheet S)

abbrev Arc := Marks.Arc P.D.Label P.J
abbrev opt := singletonKey P.name

def edge : P.Arc ↪ MarkEdge S where
  toFun a := (P.D.job a.task,P.opt a.prev,P.opt a.add)
  inj' := by
    rintro ⟨i,p,q⟩ ⟨j,s,t⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    exact Marks.Arc.mk.injEq _ _ _ _ _ _ |>.mpr
      ⟨P.D.job_inj h₁,P.opt.injective h₂,P.opt.injective h₃⟩

abbrev net : Net (List S) (MarkEdge S) where
  D := P.D
  σ := Option P.J
  E := P.Arc
  k := P.k
  key := P.opt
  edge := P.edge
  N := P.M.network

end MarkSheet

variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MarkSheet S}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).J}
    {s t : ∀ x, Option (P x).J} {a : ∀ x, (P x).Arc}
    {c : ∀ x, Fin (P x).k}

abbrev HasMark (e : Ω → R) (P : Ω → MarkSheet S) (j : ∀ x, (P x).J) :=
  Runs e (fun x => (P x).name (j x))

abbrev HasPrev (e : Ω → R) (P : Ω → MarkSheet S) (s : ∀ x, Option (P x).J) :=
  HasMaybe e (fun x => (P x).name) s

abbrev HasMarkArc (e : Ω → R) (P : Ω → MarkSheet S) (a : ∀ x, (P x).Arc) :=
  Runs e (fun x => (P x).edge (a x))

structure HasMarks (e : Ω → R) (P : Ω → MarkSheet S) : Prop where
  board : HasBoard e (fun x => (P x).D) (fun x => (P x).B)
  marks : Scan e (fun x => (P x).M.marks) (fun x => (P x).name)
  info : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {j : ∀ x, (P (p x)).J}, HasMark r (fun x => P (p x)) j →
      HasJob r (fun x => (P (p x)).D) (fun x => (P (p x)).M.label (j x)) ∧
      Runs r (fun x => (P (p x)).M.usable (j x)) ∧
      HasColumns r (fun x => (P (p x)).M.openAt (j x)) ∧
      Runs r (fun x => (P (p x)).M.gain (j x))
  permit : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label}, HasJob r (fun x => (P (p x)).D) i →
      Runs r (fun x => (P (p x)).M.permit (i x))
  gap : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {s t : ∀ x, Option (P (p x)).J},
      HasPrev r (fun x => P (p x)) s → HasPrev r (fun x => P (p x)) t →
      Runs r (fun x => (P (p x)).M.gap (s x) (t x))

theorem HasMarks.base (h : HasMarks e P) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasMarks r (fun x => P (p x)) where
  board := h.board.base p k
  marks := h.marks.base (p := p) k
  info q _ hq _ hj := h.info (p ∘ q) (k.base (p := q) hq) hj
  permit q _ hq _ hi := h.permit (p ∘ q) (k.base (p := q) hq) hi
  gap q _ hq _ _ hs ht := h.gap (p ∘ q) (k.base (p := q) hq) hs ht

theorem HasMarks.capture (h : HasMarks e P) {I : Ω → Type} {l : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasMarks (read l e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
