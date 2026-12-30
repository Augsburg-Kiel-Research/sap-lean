/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionBoard
public import SAP.CellsTimeBundleSolve

@[expose] public section

/-! The input mark network for direct reservation tests. -/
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
abbrev Source.positionMarks (D : Source) {m : ℕ} (T : Schedule D.X m)
    (r : ℚ) (a : ℕ) (g : ℤ) (V : Plan) (l u : ℕ) (H : Tiny.Layer.Table D.Label) :
    MarkSheet (Job × ℕ) where
  D := D
  m := m
  k := (palette r a g).card
  B := Layer.board T r a g V
  J := Layer.Mark D.Label
  name := D.positionToken
  M := Layer.program T r a g l u H

theorem HasSchedule.positionMarks (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u)
    (hv : HasPlan e V) (ht : HasEntries e D H) (K : ℕ) (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasMarks e (fun x => (D x).positionMarks (T x) (r x) (a x) (g x) (V x) (l x) (u x) (H x)) := by
  have hp := hr.positionPalette ha hg
  refine ⟨h.positionBoard hp hv K hk,h.positionTokens,?_,?_,?_⟩
  · intro Γ S _ p t he j hj
    have hc := h.base p he
    have hm : HasPositionToken t (fun x => D (p x)) j := hj
    exact ⟨hm.job,hm.fits hc (hr.base (p := p) he) (ha.base (p := p) he)
      (hg.base (p := p) he) (hl.base (p := p) he) (hu.base (p := p) he),
      hm.permissions hc.data (hp.base (p := p) he),hm.job.profit⟩
  · intro Γ S _ p t he i hi
    have hc := h.base p he
    have hm : HasJob t (fun x => D (p x)) i := hi
    exact (hc.contained (hl.base (p := p) he) (hu.base (p := p) he) hm).conj
      ((hr.base (p := p) he).lt (hm.room hc.data))
  · intro Γ S _ p t he v w hv hw
    exact (h.base p he).positionCredit (v := v) (w := w) (ht.base p he)
      (hl.base (p := p) he) (hu.base (p := p) he) hv hw


end SAP.Runtime
