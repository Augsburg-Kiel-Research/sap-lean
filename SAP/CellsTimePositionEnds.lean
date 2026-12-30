/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionMarks

@[expose] public section

/-! Enumerating pairs of end cells and testing which intervals can be reserved. -/
namespace SAP.Runtime
open Cells


open Position

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Tiny.Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}
    {V : Ω → Plan} {p : Ω → Place} {U : Ω → Span}

abbrev EndCode := ℤ × ℕ
abbrev SpanCode := EndCode × EndCode

def endCode : Position.grid.Cell ↪ EndCode where
  toFun p := (p.1,p.2.val)
  inj' _ _ h := Prod.ext (Prod.mk.inj h).1 (Fin.ext (Prod.mk.inj h).2)

abbrev spanCode : Span ↪ SpanCode := endCode.prodMap endCode

abbrev HasSpan (e : Ω → R) (U : Ω → Span) :=
  Runs e (fun x => spanCode (U x))

theorem HasSpan.lower (h : HasSpan e U) (hv : HasPlan e V) :
    HasPositionPlace e (fun x => ((V x).edge,(U x).1)) := hv.edge.pair h.fst

theorem HasSpan.upper (h : HasSpan e U) (hv : HasPlan e V) :
    HasPositionPlace e (fun x => ((V x).edge,(U x).2)) := hv.edge.pair h.snd

theorem HasPositionPlace.member (h : HasPositionPlace e p) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) :
    Runs e (fun x => decide (p x ∈ palette (r x) (a x) (g x))) := by
  have lower := ((hg.first ha).scaleZ (.const 256)).subZ (.const 40005)
  have upper := (((hg.addZ (.const 1)).first ha).subZ (.const 306)).scaleZ (.const 256)
  apply (((lower.leZ h.snd.fst).conj (h.snd.fst.ltZ upper)).conj (h.right.le hr)).congr
  intro x
  simp [Position.member,Position.levels,positionCode]

theorem HasSpan.legal (h : HasSpan e U) (hv : HasPlan e V) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hi : HasJob e D i) :
    Runs e (fun x => decide (Layer.legal (r x) (a x) (g x) (V x) (D x).X (i x) (U x))) := by
  have hl := h.lower hv
  have hu := h.upper hv
  exact (hl.member hr ha hg).conj ((hu.member hr ha hg).conj
    (hi.height.le ((hv.bend hu.right).sub (hv.bend hl.left))))

theorem HasSpan.hit (h : HasSpan e U) (hv : HasPlan e V) (hp : HasPositionPlace e p) :
    Runs e (fun x => decide (Position.hit (V x) (U x) (p x))) := by
  exact (hp.fst.equal hv.edge).conj (((h.lower hv).left.lt hp.right).conj
    (hp.left.lt (h.upper hv).right))

theorem HasPositionPalette.ends (h : HasPositionPalette e r a g) :
    Scan e (fun x => Layer.ends (r x) (a x) (g x)) (fun _ => endCode) := by
  unfold Layer.ends
  apply Scan.mapTo h
  exact (Runs.input _).snd.snd

theorem HasPositionPalette.spans (h : HasPositionPalette e r a g) :
    Scan e (fun x => (Layer.ends (r x) (a x) (g x)).product (Layer.ends (r x) (a x) (g x)))
      (fun _ => spanCode) := by
  unfold List.product
  apply Scan.bind h.ends
  apply Scan.mapTo h.ends.capture
  exact (Runs.input _).fst.snd.pair (Runs.input _).snd

end SAP.Runtime
