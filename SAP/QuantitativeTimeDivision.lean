/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeSorts

@[expose] public section

/-! Candidate records and elementary operations for the separator dissection. -/
namespace SAP.Runtime
open Finset

open Quantitative Dissection
namespace Split
set_option synthInstance.maxSize 512

structure Division (A : Type) where
  I : Type
  [ord : LinearOrder I]
  sep : Separator I
  key : I ↪ A
  w : I → ℚ

attribute [instance] Division.ord

namespace Division
variable {A : Type} (P : Division A)
def entry : P.I ↪ A × ℚ :=
  ⟨fun i => (P.key i,P.w i),fun _ _ h => P.key.injective (Prod.mk.inj h).1⟩

variable [Code A]

def region := pack P.entry

def rule : Rule P.I ↪ List (A × ℚ) × List (List (A × ℚ)) where
  toFun r := (P.region r.fixed,pack P.region r.children)
  inj' := by
    rintro ⟨s,t⟩ ⟨u,v⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    cases P.region.injective h₁
    cases (pack P.region).injective h₂
    rfl

def line := P.region.prodMap P.region

end Division

variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {P : Ω → Division A}
    {s t : ∀ x, Region (P x).I} {r : ∀ x, Rule (P x).I}
    {l : ∀ x, List (Region (P x).I)} {row : ∀ x, Dissection.Row (P x).I}
    {i j : ∀ x, (P x).I}

abbrev HasEntry (e : Ω → R) (P : Ω → Division A) (i : ∀ x, (P x).I) :=
  Runs e (fun x => (P x).entry (i x))
abbrev RegionOf (e : Ω → R) (P : Ω → Division A) (s : ∀ x, Region (P x).I) :=
  HasSet e (fun x => (P x).entry) s
abbrev Regions (e : Ω → R) (P : Ω → Division A) (l : ∀ x, List (Region (P x).I)) :=
  Scan e l (fun x => (P x).region)
abbrev HasSplit (e : Ω → R) (P : Ω → Division A) (r : ∀ x, Rule (P x).I) :=
  Runs e (fun x => (P x).rule (r x))
abbrev RowOf (e : Ω → R) (P : Ω → Division A) (v : ∀ x, Dissection.Row (P x).I) :=
  Scan e v (fun x => (P x).line)

theorem HasSplit.fixed (h : HasSplit e P r) :
    RegionOf e P (fun x => (r x).fixed) := h.fst
theorem HasSplit.children (h : HasSplit e P r) :
    HasSet e (fun x => (P x).region) (fun x => (r x).children) := h.snd

theorem RegionOf.weight (h : RegionOf e P s) :
    Runs e (fun x => (s x).sum (P x).w) :=
  HasSet.sum h _ HasSet.item.snd

structure CanSplit (e : Ω → R) (P : Ω → Division A) : Prop where
  sorted : Sorts e (fun x => (P x).entry)
  cmp : ∀ {Γ : Type 1} {B : Type} [Code B] (p : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (p y)) → ∀ {i j : ∀ y, (P (p y)).I},
      HasEntry z (fun y => P (p y)) i → HasEntry z (fun y => P (p y)) j →
      Runs z (fun y => decide ((P (p y)).sep.before (i y) (j y))) ∧
      Runs z (fun y => decide ((P (p y)).sep.after (i y) (j y)))

theorem CanSplit.pull (h : CanSplit e P) (p : Γ → Ω) {z : Γ → B}
    (hz : Runs z (fun y => e (p y))) : CanSplit z (fun y => P (p y)) := by
  refine ⟨Sorts.pull h.sorted p hz,?_⟩
  intro Γ' _ _ q r hr i j hi hj
  exact h.cmp (p ∘ q) (hz.base (p := q) hr) hi hj

theorem CanSplit.capture (h : CanSplit e P) {I : Ω → Type} {v : ∀ x, List (I x)}
    {a : ∀ x, I x → B} :
    CanSplit (Runtime.read v e a) (fun u => P u.w) :=
  h.pull Cursor.w (Runs.input _).fst

end Split

end SAP.Runtime
