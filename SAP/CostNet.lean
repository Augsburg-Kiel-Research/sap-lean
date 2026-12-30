/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeGraph
public import SAP.CellsNetwork
public import SAP.CostMax

@[expose] public section

/-! A layered network is given by its vertex list and its outgoing edges.
Edge records need only carry the information required by the local tests. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

structure Net (S F : Type) where
  D : Source
  σ : Type
  E : Type
  [ds : DecidableEq σ]
  k : ℕ
  key : σ ↪ S
  edge : E ↪ F
  N : Network D.Label σ E k

attribute [instance] Net.ds
namespace Net
variable (B : Net S F)

def route (l : List B.E) := l.map B.edge
def row (r : Network.Row B.σ B.E) := r.map fun t => (B.key t.1,B.route t.2)
def branches (i : B.D.Label) (s : B.σ) := B.N.edges i s
def layer (i : B.D.Label) := B.N.vertices.flatMap (B.branches i)
def pool (l : List B.D.Label) := B.route (l.flatMap B.layer)

abbrev arena {m : ℕ} (T : Schedule B.D.X m) : Arena S (F × ℚ) where
  D := B.D
  σ := B.σ
  E := B.E × ℚ
  k := B.k
  key := B.key
  edge := B.edge.prodMap (Function.Embedding.refl ℚ)
  G := B.N.graph T

end Net
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

abbrev HasNetVertex (e : Ω → R) (P : Ω → Net S F) (s : ∀ x, (P x).σ) :=
  Runs e (fun x => (P x).key (s x))

abbrev HasStep (e : Ω → R) (P : Ω → Net S F) (a : ∀ x, (P x).E) :=
  Runs e (fun x => (P x).edge (a x))

abbrev HasRoute (e : Ω → R) (P : Ω → Net S F) (l : ∀ x, List (P x).E) :=
  Scan e l (fun x => (P x).edge)

abbrev HasNetRow (e : Ω → R) (P : Ω → Net S F)
    (r : ∀ x, Network.Row (P x).σ (P x).E) :=
  Runs e (fun x => (P x).row (r x))

structure HasNet (e : Ω → R) (P : Ω → Net S F) : Prop where
  data : HasInput e (fun x => (P x).D)
  start : HasNetVertex e P (fun x => (P x).N.start)
  vertices : Scan e (fun x => (P x).N.vertices) (fun x => (P x).key)
  edges : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label} {s : ∀ x, (P (p x)).σ},
      HasJob r (fun x => (P (p x)).D) i → HasNetVertex r (fun x => P (p x)) s →
      HasRoute r (fun x => P (p x)) (fun x => (P (p x)).N.edges (i x) (s x))
  info : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {a : ∀ x, (P (p x)).E}, HasStep r (fun x => P (p x)) a →
      HasNetVertex r (fun x => P (p x)) (fun x => (P (p x)).N.dst (a x)) ∧
      Runs r (fun x => (P (p x)).N.reward (a x)) ∧
      HasColumns r (fun x => (P (p x)).N.limit (a x)) ∧
      HasColumns r (fun x => (P (p x)).N.allowed (a x))

theorem HasNet.base (h : HasNet e P) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasNet r (fun x => P (p x)) where
  data := h.data.base (p := p) k
  start := h.start.base (p := p) k
  vertices := h.vertices.base (p := p) k
  edges q _ hk _ _ hi hs := h.edges (p ∘ q) (k.base (p := q) hk) hi hs
  info q _ hk _ ha := h.info (p ∘ q) (k.base (p := q) hk) ha

theorem HasNet.capture (h : HasNet e P) {A : Type} [Code A]
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    HasNet (read l e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
