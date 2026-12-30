/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeExpiry

@[expose] public section

/-! Encoding a network with both marked intervals and direct multi-cell reservations. -/
namespace SAP.Runtime
open Cells


open Bundles
variable {S F : Type}

structure BundleSheet (S F : Type) extends MarkSheet S where
  α : Type
  [decA : DecidableEq α]
  key : α ↪ F
  bundles : Bundles D.Label α k

attribute [instance] BundleSheet.decA

abbrev BundleNode (S : Type) := List S × List ℕ
abbrev BundleEdge (S F : Type) := Job × MarkEdge S × List ℕ × List F

namespace BundleSheet
variable (P : BundleSheet S F)

abbrev Exp := Expiry P.m P.k
abbrev Node := Option P.J × P.Exp
abbrev Edge := Bundles.Arc P.D.Label P.α P.Arc P.m P.k
abbrev pick := singletonKey P.key

def arc : P.Edge ↪ BundleEdge S F where
  toFun a := (P.D.job a.task,P.edge a.raw,expiryCode P.m P.k a.input,P.pick a.bundle)
  inj' := by
    rintro ⟨i,u,v,q⟩ ⟨j,r,w,t⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₃
    exact Bundles.Arc.mk.injEq _ _ _ _ _ _ _ _ |>.mpr
      ⟨P.D.job_inj h₁,P.edge.injective h₂,(expiryCode P.m P.k).injective h₃,P.pick.injective h₄⟩

abbrev graph : Net (BundleNode S) (BundleEdge S F) where
  D := P.D
  σ := P.Node
  E := P.Edge
  k := P.k
  key := P.opt.prodMap (expiryCode P.m P.k)
  edge := P.arc
  N := P.bundles.network P.B.T P.M.network P.M.idle

end BundleSheet

variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code F] [Code A]
    {e : Ω → R} {P : Ω → BundleSheet S F}
    {i : ∀ x, (P x).D.Label} {a : ∀ x, (P x).Arc}
    {v : ∀ x, (P x).Exp} {q : ∀ x, Option (P x).α} {c : ∀ x, Fin (P x).k}
    {s : ∀ x, (P x).Node} {b : ∀ x, (P x).Edge}

abbrev HasBundleArc (e : Ω → R) (P : Ω → BundleSheet S F) (b : ∀ x, (P x).Edge) :=
  Runs e (fun x => (P x).arc (b x))

abbrev HasPick (e : Ω → R) (P : Ω → BundleSheet S F) (q : ∀ x, Option (P x).α) :=
  HasMaybe e (fun x => (P x).key) q

structure HasBundles (e : Ω → R) (P : Ω → BundleSheet S F) : Prop where
  marks : HasMarks e (fun x => (P x).toMarkSheet)
  choices : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label}, HasJob r (fun x => (P (p x)).D) i →
      Scan r (fun x => (P (p x)).bundles.choices (i x)) (fun x => (P (p x)).key)
  covers : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (P (p x)).D.Label}, HasJob r (fun x => (P (p x)).D) i →
    ∀ {a : ∀ x, (P (p x)).α}, Runs r (fun x => (P (p x)).key (a x)) →
      HasColumns r (fun x => (P (p x)).bundles.covers (i x) (a x))

theorem HasBundles.base (h : HasBundles e P) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) : HasBundles r (fun x => P (p x)) where
  marks := h.marks.base p k
  choices q _ hq _ hi := h.choices (p ∘ q) (k.base (p := q) hq) hi
  covers q _ hq _ hi _ ha := h.covers (p ∘ q) (k.base (p := q) hq) hi ha

theorem HasBundles.capture (h : HasBundles e P) {I : Ω → Type} {l : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasBundles (read l e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
