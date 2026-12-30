/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionEnds

@[expose] public section

/-! The complete reservation sheet for an interval of the two-scale comparison. -/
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

theorem HasSpan.covers (h : HasSpan e U) (hv : HasPlan e V)
    (hp : HasPositionPalette e r a g) :
    HasColumns e (fun x c => decide (Position.hit (V x) (U x)
      (Layer.index (r x) (a x) (g x) c).val)) := by
  let v := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let ctx := read v e (fun _ i => i.val)
  have hq : HasPositionPalette ctx (fun u => r u.w) (fun u => a u.w) (fun u => g u.w) := hp.capture
  have hc : Runs ctx (fun u => u.item.val) := Runs.item _ _ _
  have hh := hq.get (c := fun u : Cursor v => u.item) hc
  have hs : HasSpan ctx (fun u => U u.w) := h.capture
  apply hp.count.columns
  exact hs.hit hv.capture hh

theorem HasJob.positions (h : HasJob e D i) (hv : HasPlan e V) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) :
    Scan e (fun x => (Layer.bundles (r x) (a x) (g x) (V x) (D x).X).choices (i x))
      (fun _ => spanCode) := by
  let v := fun x => Layer.ends (r x) (a x) (g x)
  let ctx := read (fun x => (v x).product (v x)) e (fun _ => spanCode)
  have hi : HasJob ctx (fun u => D u.w) (fun u => i u.w) := h.capture
  have hs : HasSpan ctx (fun u => u.item) := Runs.item _ _ _
  exact Scan.filter (hr.positionPalette ha hg).spans
    (fun x t => decide (Layer.legal (r x) (a x) (g x) (V x) (D x).X (i x) t))
    (hs.legal hv.capture hr.capture ha.capture hg.capture hi)

abbrev Source.positionBundles (D : Source) {m : ℕ} (T : Schedule D.X m)
    (r : ℚ) (a : ℕ) (g : ℤ) (V : Plan) (l u : ℕ) (H : Tiny.Layer.Table D.Label) :
    BundleSheet (Job × ℕ) SpanCode where
  toMarkSheet := D.positionMarks T r a g V l u H
  α := Span
  key := spanCode
  bundles := Layer.bundles r a g V D.X

theorem HasSchedule.positionBundles (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u)
    (hv : HasPlan e V) (ht : HasEntries e D H) (K : ℕ)
    (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasBundles e (fun x => (D x).positionBundles (T x) (r x) (a x) (g x)
      (V x) (l x) (u x) (H x)) := by
  refine ⟨h.positionMarks hr ha hg hl hu hv ht K hk,?_,?_⟩
  · intro Γ S _ p t he i hi
    have hh : HasJob t (fun x => D (p x)) i := hi
    exact hh.positions (hv.base p he) (hr.base (p := p) he)
      (ha.base (p := p) he) (hg.base (p := p) he)
  · intro Γ S _ p t he i hi v hs
    have hh : HasSpan t v := hs
    exact hh.covers (hv.base p he) ((hr.positionPalette ha hg).base (p := p) he)

end SAP.Runtime
