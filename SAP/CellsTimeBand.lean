/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeOpen
public import SAP.CellsTimeMarkSolve

@[expose] public section

/-! One second-comparison layer uses input marks and the previously solved interval table. -/
namespace SAP.Runtime
open Cells


open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}

abbrev Source.bandMarks (D : Source) {m : ℕ} (T : Schedule D.X m)
    (r : ℚ) (a : ℕ) (g : ℤ) (l u : ℕ) (H : Layer.Table D.Label) :
    MarkSheet (Job × ℕ) where
  D := D
  m := m
  k := (palette r a g).card
  B := Layer.board T r a g
  J := Layer.Mark D.Label
  name := D.token
  M := Layer.program T r a g l u H

theorem HasSchedule.bandMarks (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u)
    (ht : HasEntries e D H) (K : ℕ) (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasMarks e (fun x => (D x).bandMarks (T x) (r x) (a x) (g x) (l x) (u x) (H x)) := by
  have hp := hr.palette ha hg
  refine ⟨h.board hp K hk,h.tokens,?_,?_,?_⟩
  · intro Γ S _ p t he j hj
    have hc := h.base p he
    have hm : HasToken t (fun x => D (p x)) j := hj
    exact ⟨hm.job,hm.fits hc (hr.base (p := p) he) (ha.base (p := p) he)
      (hg.base (p := p) he) (hl.base (p := p) he) (hu.base (p := p) he),
      hm.permissions hc.data (hp.base (p := p) he),hm.job.profit⟩
  · intro Γ S _ p t he i hi
    have hc := h.base p he
    have hm : HasJob t (fun x => D (p x)) i := hi
    exact (hc.contained (hl.base (p := p) he) (hu.base (p := p) he) hm).conj
      ((hr.base (p := p) he).lt (hm.room hc.data))
  · intro Γ S _ p t he v w hv hw
    exact (h.base p he).credit (v := v) (w := w) (ht.base p he)
      (hl.base (p := p) he) (hu.base (p := p) he) hv hw

end SAP.Runtime
