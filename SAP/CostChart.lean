/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBoard
public import SAP.CostNetGraph
public import SAP.CellsTimeMaybe
public import SAP.CellsDiagramOutput

@[expose] public section

/-! A layered diagram with designated terminal vertices. Edges need not exist at dead ends. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

structure Chart (S F : Type) where
  D : Source
  σ : Type
  E : Type
  [ds : DecidableEq σ]
  k : ℕ
  key : σ ↪ S
  edge : E ↪ F
  G : Diagram D.Label σ E k

attribute [instance] Chart.ds
namespace Chart
variable (A : Chart S F)

abbrev net {m : ℕ} (T : Schedule A.D.X m) : Net S (List F) where
  D := A.D
  σ := A.σ
  E := Option A.E
  k := A.k
  key := A.key
  edge := singletonKey A.edge
  N := A.G.network T

abbrev Output := Network.Solution A.D.Label A.E A.k

def result (z : A.Output) :=
  (z.route.map A.edge,A.D.tab (fun i => (z.cell i).map Fin.val),
    A.D.answer ⟨assigned z.cell,z.addr⟩)

end Chart

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Chart S F}

abbrev HasSite (e : Ω → R) (P : Ω → Chart S F) (s : ∀ x, (P x).σ) :=
  Runs e (fun x => (P x).key (s x))

abbrev HasArcKey (e : Ω → R) (P : Ω → Chart S F) (a : ∀ x, (P x).E) :=
  Runs e (fun x => (P x).edge (a x))

structure HasChart (e : Ω → R) (P : Ω → Chart S F) : Prop where
  data : HasInput e (fun x => (P x).D)
  start : HasSite e P (fun x => (P x).G.start)
  vertices : Scan e (fun x => (P x).G.vertices) (fun x => (P x).key)
  accept : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {s : ∀ x, (P (p x)).σ}, HasSite r (fun x => P (p x)) s →
      Runs r (fun x => (P (p x)).G.accepts (s x))
  edges : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label} {s : ∀ x, (P (p x)).σ},
      HasJob r (fun x => (P (p x)).D) i → HasSite r (fun x => P (p x)) s →
      Scan r (fun x => (P (p x)).G.edges (i x) (s x)) (fun x => (P (p x)).edge)
  info : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {a : ∀ x, (P (p x)).E}, HasArcKey r (fun x => P (p x)) a →
      HasSite r (fun x => P (p x)) (fun x => (P (p x)).G.dst (a x)) ∧
      Runs r (fun x => (P (p x)).G.reward (a x)) ∧
      HasColumns r (fun x => (P (p x)).G.limit (a x)) ∧
      HasColumns r (fun x => (P (p x)).G.allowed (a x))

theorem HasChart.base (h : HasChart e P) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasChart r (fun x => P (p x)) where
  data := h.data.base (p := p) k
  start := h.start.base (p := p) k
  vertices := h.vertices.base (p := p) k
  accept q _ hk _ hs := h.accept (p ∘ q) (k.base (p := q) hk) hs
  edges q _ hk _ _ hi hs := h.edges (p ∘ q) (k.base (p := q) hk) hi hs
  info q _ hk _ ha := h.info (p ∘ q) (k.base (p := q) hk) ha

theorem HasChart.capture (h : HasChart e P) {A : Type} [Code A]
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    HasChart (read l e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
