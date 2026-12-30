/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSharpMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

@[expose] public section

/-!
# Uniform deterministic algorithms on encoded observations

An input may be described by a mathematical instance with abstract labels,
proofs of validity, and functions on labels. Only the data in the specified
input record are given to the machine. A realization works uniformly for
all descriptions, including descriptions with different label types.
-/

namespace SAP.Runtime
open Turing.MultiTapeTM

/-- Rational data use the binary encoding from CSLib. Natural numbers here
are table indices and small counters. Binary natural numbers may be stored
separately, without converting them to unary. -/
class Code (α : Type) where
  code : α ↪ List Bool

export Code (code)

instance : Code ℚ := ⟨encRat⟩
instance : Code ℕ := ⟨encUnary⟩
instance : Code Bool := ⟨encBool⟩
instance {A B} [Code A] [Code B] : Code (A × B) := ⟨encProd code code⟩
instance {A} [Code A] : Code (List A) := ⟨encList code⟩
instance {A} [Code A] : Code (Option A) := ⟨encOption code⟩

def bits {A} [Code A] (a : A) := (code a).length

variable {Ω Γ : Type*} {R S A B : Type} [Code R] [Code S] [Code A] [Code B]

/-- There is a total deterministic polynomial-time machine on records
which realizes the requested output on every indicated input. -/
def Runs (input : Ω → R) (output : Ω → A) : Prop :=
  ∃ g : R → A, ComputableInPolyTime g code code ∧ ∀ x, g (input x) = output x

/-- Bit-size bound measured on the machine input. -/
abbrev Bound (input : Ω → R) (n : Ω → ℕ) := PolyBounded (fun x => bits (input x)) n

namespace Runs
variable {e : Ω → R} {f : Ω → A} {g : Ω → B}

theorem input (e : Ω → R) : Runs e e := ⟨_, .id', fun _ => rfl⟩

theorem const (a : A) : Runs e (fun _ => a) :=
  ⟨_, .const a, fun _ => rfl⟩

theorem congr (h : Runs e f) {f' : Ω → A} (he : ∀ x, f x = f' x) : Runs e f' :=
  funext he ▸ h

theorem reindex (h : Runs e f) (p : Γ → Ω) :
    Runs (fun y => e (p y)) (fun y => f (p y)) := by
  obtain ⟨a,ha,hs⟩ := h
  exact ⟨a,ha,fun y => hs (p y)⟩

theorem trans (h : Runs e f) (hf : Runs f g) : Runs e g := by
  obtain ⟨a,ha,hs⟩ := h
  obtain ⟨b,hb,ht⟩ := hf
  exact ⟨_,hb.comp ha,fun x => (congrArg b (hs x)).trans (ht x)⟩

theorem base (h : Runs e f) {p : Γ → Ω} {r : Γ → S}
    (hr : Runs r (fun x => e (p x))) : Runs r (fun x => f (p x)) :=
  hr.trans (h.reindex p)

theorem call (h : Runs e f) {F : A → B} (ht : ComputableInPolyTime F code code) :
    Runs e (fun x => F (f x)) :=
  h.trans ⟨F,ht,fun _ => rfl⟩

theorem pair (h : Runs e f) (k : Runs e g) : Runs e (fun x => (f x,g x)) := by
  obtain ⟨a,ha,hs⟩ := h
  obtain ⟨b,hb,ht⟩ := k
  exact ⟨_,ha.prod hb,fun x => Prod.ext (hs x) (ht x)⟩

theorem fst {v : Ω → A × B} (h : Runs e v) : Runs e (fun x => (v x).1) :=
  h.call (ComputableInPolyTime.fst code code)

theorem snd {v : Ω → A × B} (h : Runs e v) : Runs e (fun x => (v x).2) :=
  h.call (ComputableInPolyTime.snd code code)

/-- Adding temporary data preserves access to captured parameters. -/
theorem lift (h : Runs e f) (p : Γ → Ω) (r : Γ → S) :
    Runs (fun x => (e (p x),r x)) (fun x => f (p x)) :=
  h.base (p := p) (input _).fst

theorem size (h : Runs e f) : Bound e (fun x => bits (f x)) := by
  obtain ⟨a,ha,hs⟩ := h
  exact ha.polyBounded_length.comp (g := e) (size := fun x => bits (e x))
    PolyBounded.self |>.mono (fun x => by rw [← hs]; exact le_rfl)

theorem bound {n : Ω → ℕ} (h : Runs e n) : Bound e n :=
  h.size.mono fun x => by
    change n x ≤ (encUnary (n x)).length
    simp [encUnary_apply]

theorem length (h : Runs e f) : Runs e (fun x => bits (f x)) :=
  h.call (ComputableInPolyTime.encoding_length code)

theorem equal [DecidableEq A] (h : Runs e f) {u : Ω → A} (hu : Runs e u) :
    Runs e (fun x => decide (f x = u x)) :=
  (h.pair hu).call (ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.fst code code) (ComputableInPolyTime.snd code code))

theorem branch {p : Ω → Prop} [DecidablePred p] {u : Ω → A}
    (hp : Runs e (fun x => decide (p x))) (h : Runs e f) (k : Runs e u) :
    Runs e (fun x => if p x then f x else u x) := by
  obtain ⟨a,ha,hs⟩ := h
  obtain ⟨b,hb,ht⟩ := k
  obtain ⟨d,hd,hq⟩ := hp
  refine ⟨_,hd.cond' ha hb,fun x => ?_⟩
  simp only [hs,ht,hq]
  by_cases hx : p x <;> simp [hx]

theorem split {p : Ω → Prop} [DecidablePred p] (hp : Runs e (fun x => decide (p x)))
    (yes : Runs (fun x : Subtype p => e x) (fun x => f x))
    (no : Runs (fun x : {x // ¬p x} => e x) (fun x => f x)) : Runs e f := by
  obtain ⟨a,ha,hs⟩ := yes
  obtain ⟨b,hb,ht⟩ := no
  apply (hp.branch ((input e).call ha) ((input e).call hb)).congr
  intro x
  split
  · next hx => exact hs ⟨x,hx⟩
  · next hx => exact ht ⟨x,hx⟩

theorem realize {F : A → B} (h : Runs (fun a : A => a) F) :
    ComputableInPolyTime F code code := by
  obtain ⟨a,ha,hs⟩ := h
  exact funext hs ▸ ha

end Runs
end SAP.Runtime
