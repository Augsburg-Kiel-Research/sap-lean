/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeCoin
public import SAP.RuntimeTokens

@[expose] public section

/-! # Computing one successor of the counter automaton -/
namespace SAP.Runtime
open Cells

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}


abbrev ClockCode := List RecordCode

def singletonKey {I A : Type} (a : I ↪ A) : Option I ↪ List A where
  toFun x := x.toList.map a
  inj' := by
    intro x y he
    cases x <;> cases y <;> simp_all

def clockKey {ι : Type} {X : Instance ι} {m k : ℕ} (C : Fixed.Config X m k) :
    C.State ↪ List ClockCode := singletonKey (Clocks.state C.n m k)

variable {q : ∀ x, Fin (k x) → RecordState}

theorem HasConfig.admit (h : HasConfig e D C) (hq : HasClocks e q) :
    Runs e (fun x => clockKey (C x) ((C x).admit (q x))) := by
  let c := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hc : HasClocks c (fun u => q u.w) := hq.capture
  have v := hc.apply (i := fun u => u.item) (Runs.item _ _ _)
  have b := ((Runs.const 1).sub ((Runs.const 4).mul h.eta)).mul h.tokens.cast
  have test := h.cols.forallFin (fun x j => ((q x j).tree.size : ℚ) ≤
    (1-4*(C x).η)*(C x).n) (v.tree.size.cast.le b.capture)
  apply (test.branch (hq.cap h.tokens h.times h.cols).single (.const [])).congr
  intro x
  simp only [Fixed.Config.admit]
  split <;> rfl

theorem HasConfig.next (h : HasConfig e D C) (hq : HasClocks e q)
    (hi : HasJob e D i) (hc : Runs e (fun x => (c x).val))
    (ok : ∀ x, (C x).allowed (i x) (c x)) (b : Bool) :
    Runs e (fun x => clockKey (C x) ((C x).next (q x) (i x) (c x) b)) := by
  have coin := h.coin hi hc ok
  exact h.admit (hq.advance h.cols h.depth h.leaves
    (a := fun x => (C x).arrival (i x) (c x) b) (h.first.apply hi) (h.last.apply hi)
    hc (coin.tokens b))

theorem HasConfig.initial (h : HasConfig e D C) :
    Runs e (fun x => clockKey (C x) (C x).initial) :=
  (HasClocks.empty h.cols).single

theorem HasConfig.value (h : HasConfig e D C) :
    Runs e (fun x => (C x).U) := (Scan.count h.ids).cast.mul h.price

theorem HasConfig.cost (h : HasConfig e D C) :
    Runs e (fun x => (C x).U / (Scale.padded (C x).η (C x).N : ℚ)^4) := by
  obtain ⟨η,_,_,hη⟩ := h.accuracy
  apply (h.value.div ((h.padded.padded η).cast.pow (.const 4))).congr
  intro x
  simp [hη]

end SAP.Runtime
