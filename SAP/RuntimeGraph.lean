/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSlots
public import SAP.CellsGraph

@[expose] public section

/-! # Encodings for weighted graphs and their transition algorithms -/
namespace SAP.Runtime
open Cells

structure Arena (S F : Type) where
  D : Source
  σ : Type
  E : Type
  k : ℕ
  key : σ ↪ S
  edge : E ↪ F
  G : Graph D.Label σ E k

variable {Ω Γ : Type 1} {R T S F : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Arena S F}

abbrev HasNode (e : Ω → R) (P : Ω → Arena S F) (s : ∀ x, (P x).σ) :=
  Runs e (fun x => (P x).key (s x))

abbrev HasEdge (e : Ω → R) (P : Ω → Arena S F) (a : ∀ x, (P x).E) :=
  Runs e (fun x => (P x).edge (a x))

abbrev HasEdges (e : Ω → R) (P : Ω → Arena S F) (l : ∀ x, List (P x).E) :=
  Scan e l (fun x => (P x).edge)

structure HasArena (e : Ω → R) (P : Ω → Arena S F) : Prop where
  data : HasInput e (fun x => (P x).D)
  start : HasNode e P (fun x => (P x).G.start)
  vertices : Scan e (fun x => (P x).G.vertices) (fun x => (P x).key)
  edges : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label} {s : ∀ x, (P (p x)).σ},
      HasJob r (fun x => (P (p x)).D) i → HasNode r (fun x => P (p x)) s →
      HasEdges r (fun x => P (p x)) (fun x => (P (p x)).G.edges (i x) (s x))
  info : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {a : ∀ x, (P (p x)).E}, HasEdge r (fun x => P (p x)) a →
      HasNode r (fun x => P (p x)) (fun x => (P (p x)).G.dst (a x)) ∧
      Runs r (fun x => (P (p x)).G.loss (a x)) ∧
      HasColumns r (fun x => (P (p x)).G.limit (a x)) ∧
      HasColumns r (fun x => (P (p x)).G.allowed (a x))

theorem HasArena.base (h : HasArena e P) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasArena r (fun x => P (p x)) where
  data := h.data.base (p := p) k
  start := h.start.base (p := p) k
  vertices := h.vertices.base (p := p) k
  edges q _ hk _ _ hi hs := h.edges (p ∘ q) (k.base (p := q) hk) hi hs
  info q _ hk _ ha := h.info (p ∘ q) (k.base (p := q) hk) ha

theorem HasArena.capture (h : HasArena e P) {A : Type} [Code A]
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    HasArena (read l e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
