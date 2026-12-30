/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionRead
public import SAP.CellsTimeBound

@[expose] public section

/-! A polynomial algorithm for each interval, with the number of columns bounded uniformly by the mesh. -/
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

theorem HasSchedule.positionEntryAt (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u) (hv : HasPlan e V) (ht : HasEntries e D H)
    (ok : ∀ x, 2*r x ≤ (D x).X.capacity) (K : ℕ)
    (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasAnswer e D (fun x => Layer.entry (T x) (r x) (a x) (g x) (V x) (l x) (u x) (H x) (ok x)) := by
  let z := fun x => Layer.solve (T x) (r x) (a x) (g x) (V x) (ok x) (l x) (u x) (H x)
  have hc := (h.positionBundles hr ha hg hl hu hv ht K hk).joint
    (fun x => Layer.geometry (T x) (r x) (a x) (g x) (V x) (ok x))
    Quantitative.Cutoff.η (by norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n])
    (by norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n])
  have hs : HasPositionTokens e D (fun x => (z x).route) := hc.marks
  have hb : HasAnswer e D (fun x => ⟨assigned (z x).cell,(z x).addr⟩) := hc.selection
  have hd : HasTab e D (fun x i => singletonKey spanCode ((z x).bundle i)) := hc.bundle
  exact (h.positionWeave ht hl hu hs).combine (hv.read (b := z) h.data hd hb) h.data

theorem HasSchedule.positionEntry (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u) (hv : HasPlan e V) (ht : HasEntries e D H)
    (ok : ∀ x, 2*r x ≤ (D x).X.capacity) :
    HasAnswer e D (fun x => Layer.entry (T x) (r x) (a x) (g x) (V x) (l x) (u x) (H x) (ok x)) := by
  apply (hr.positionPalette ha hg).count.byCount _ (fun x => Position.size (r x) (a x) (g x))
  intro K
  let p := fun x : {x // (palette (r x) (a x) (g x)).card = K} => x.val
  exact (h.base p (Runs.input _)).positionEntryAt (hr.reindex p) (ha.reindex p) (hg.reindex p)
    (hl.reindex p) (hu.reindex p) (hv.base p (Runs.input _)) (ht.base p (Runs.input _)) (fun x => ok (p x)) K
    (fun x => x.property)

theorem HasSchedule.positionNext (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hv : HasPlan e V) (ht : HasEntries e D H)
    (ok : ∀ x, 2*r x ≤ (D x).X.capacity) :
    HasEntries e D (fun x l u => Layer.entry (T x) (r x) (a x) (g x) (V x) l u (H x) (ok x)) := by
  constructor
  intro Γ S _ p t he l u hl hu
  exact (h.base p he).positionEntry (hr.base (p := p) he) (ha.base (p := p) he)
    (hg.base (p := p) he) hl hu (hv.base p he) (ht.base p he) (fun x => ok (p x))


end SAP.Runtime
