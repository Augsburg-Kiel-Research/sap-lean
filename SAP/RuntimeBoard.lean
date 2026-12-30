/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeIndex
public import SAP.RuntimeDrawing
public import SAP.CellsFirst

@[expose] public section

/-! # The cell board and its materialized list of vertices -/
namespace SAP.Runtime
open Cells

structure Sheet where
  D : Source
  m : ℕ
  k : ℕ
  B : Board D.X m k

abbrev ArcCode := Job × List ℕ × List ℕ × ℕ

namespace Sheet
variable (P : Sheet)

def vertex : P.B.Vertex ↪ List ℕ where
  toFun x := P.D.tab x.val
  inj' := by
    intro x y he
    apply Subtype.ext
    funext i
    have eq := congrArg (fun l : List ℕ => l[P.D.index i]?) he
    simpa only [Source.tab_index,Option.some.injEq] using eq

def arc : P.B.Arc ↪ ArcCode where
  toFun a := (P.D.job a.task,P.vertex a.src,P.vertex a.dst,a.code)
  inj' := by
    rintro ⟨i,x,y,n⟩ ⟨j,u,v,m⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₃
    cases P.D.job_inj h₁
    cases P.vertex.injective h₂
    cases P.vertex.injective h₃
    cases h₄
    rfl

theorem allRows (seen future : List P.D.Label) :
    (P.D.trace P.B.grid P.B.permit seen future).flatten =
      (P.B.allRows seen future).map P.D.tab := by
  induction seen generalizing future with
  | nil => simp [Source.trace,Board.allRows]; rfl
  | cons i l ih =>
    simp only [Source.trace,List.flatten_cons,Board.allRows,List.map_append,ih]
    rfl

end Sheet

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A] {e : Ω → R}
    {P : Ω → Sheet}

abbrev HasVertex (e : Ω → R) (P : Ω → Sheet) (v : ∀ x, (P x).B.Vertex) :=
  Runs e (fun x => (P x).vertex (v x))

abbrev HasArc (e : Ω → R) (P : Ω → Sheet) (a : ∀ x, (P x).B.Arc) :=
  Runs e (fun x => (P x).arc (a x))

structure HasSheet (e : Ω → R) (P : Ω → Sheet) : Prop where
  gate : Gate e (fun x => (P x).D) (fun x => (P x).B.grid) (fun x => (P x).B.permit)
  ids : HasJobs e (fun x => (P x).D) (fun x => (P x).B.T.ids)
  base : HasAnswer e (fun x => (P x).D) (fun x => (P x).B.base)
  table : HasStates e (fun x => (P x).D) (fun x => (P x).B.table)

theorem HasSheet.make
    (h : Gate e (fun x => (P x).D) (fun x => (P x).B.grid) (fun x => (P x).B.permit))
    (clock : ∀ x, (P x).B.T.ids = ((P x).D.X.arrivals (P x).D.ids).reverse)
    (q : ℕ) (hb : ∀ x, ∀ i, ∀ b, (P x).B.permit i b →
      (P x).D.X.capacity ≤ q * (P x).D.X.height i) :
    HasSheet e P := by
  have ids : HasJobs e (fun x => (P x).D) (fun x => (P x).B.T.ids) :=
    h.data.ids.arrivals.rev.congr fun x => congrArg (List.map _) (clock x).symm
  refine ⟨h,ids,h.run ids q (fun x => (P x).B.T.nodup) (fun x i _ => hb x i),?_⟩
  have ht := h.trace h.data.ids q (fun x => (P x).D.nodup) (fun x i _ => hb x i)
  apply ht.join.congr
  intro x
  rw [Sheet.allRows]
  exact congrArg (fun l => ((P x).B.allRows l []).map (P x).D.tab) (clock x).symm

theorem HasSheet.rebase (h : HasSheet e P) (p : Γ → Ω) {r : Γ → S}
    (k : Runs r (fun x => e (p x))) : HasSheet r (fun x => P (p x)) :=
  ⟨h.gate.base p k,h.ids.base (p := p) k,h.base.base (p := p) k,h.table.base (p := p) k⟩

theorem HasSheet.capture (h : HasSheet e P) {I : Ω → Type} {l : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasSheet (read l e a) (fun u => P u.w) :=
  h.rebase Cursor.w (Runs.input _).fst

theorem HasSheet.vertices (h : HasSheet e P) :
    Scan e (fun x => (P x).B.graph.vertices) (fun x => (P x).vertex) :=
  Scan.attach h.table

theorem HasSheet.initial (h : HasSheet e P) :
    HasVertex e P (fun x => (P x).B.initial) := h.gate.data.zeros

end SAP.Runtime
