/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBand
public import SAP.CellsTimeWeave
public import SAP.CellsTimeBound

@[expose] public section

/-! Computing each entry of the positive-mark recurrence with the true, possibly empty, palette. -/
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

theorem HasSchedule.entryAt (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u) (ht : HasEntries e D H)
    (ok : ∀ x, 2*r x ≤ (D x).X.capacity) (K : ℕ)
    (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasAnswer e D (fun x => Layer.entry (T x) (r x) (a x) (g x) (l x) (u x) (H x) (ok x)) := by
  let z := fun x => Layer.solve (T x) (r x) (a x) (g x) (ok x) (l x) (u x) (H x)
  have hc := (h.bandMarks hr ha hg hl hu ht K hk).solve
    (fun x => Layer.geometry (T x) (r x) (a x) (g x) (ok x))
    Quantitative.Cutoff.η (by norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n])
    (by norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n])
  have hs : HasTokens e D (fun x => (z x).marks) := hc.marks
  have hb : HasAnswer e D (fun x => ⟨assigned (z x).cell,(z x).addr⟩) := hc.selection
  exact (h.weave ht hl hu hs).combine hb h.data

theorem HasSchedule.entry (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u) (ht : HasEntries e D H)
    (ok : ∀ x, 2*r x ≤ (D x).X.capacity) :
    HasAnswer e D (fun x => Layer.entry (T x) (r x) (a x) (g x) (l x) (u x) (H x) (ok x)) := by
  apply (hr.palette ha hg).count.byCount _ (fun x => Tiny.size (r x) (a x) (g x))
  intro K
  let p := fun x : {x // (palette (r x) (a x) (g x)).card = K} => x.val
  exact (h.base p (Runs.input _)).entryAt (hr.reindex p) (ha.reindex p) (hg.reindex p)
    (hl.reindex p) (hu.reindex p) (ht.base p (Runs.input _)) (fun x => ok (p x)) K
    (fun x => x.property)

theorem HasSchedule.nextEntries (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (ht : HasEntries e D H)
    (ok : ∀ x, 2*r x ≤ (D x).X.capacity) :
    HasEntries e D (fun x l u => Layer.entry (T x) (r x) (a x) (g x) l u (H x) (ok x)) := by
  constructor
  intro Γ S _ p t he l u hl hu
  exact (h.base p he).entry (hr.base (p := p) he) (ha.base (p := p) he)
    (hg.base (p := p) he) hl hu (ht.base p he) (fun x => ok (p x))

end SAP.Runtime
