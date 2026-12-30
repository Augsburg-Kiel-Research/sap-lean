/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionRoll
public import SAP.CellsTimePositionEntry
public import SAP.CellsTimeTableIteration

@[expose] public section

/-! Evaluating the sequence of position tables with bounded live storage. -/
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

theorem HasSchedule.positionSpan (h : HasSchedule e D T) (ha : Runs e a) :
    Runs e (fun x => Layer.span (T x) (a x)) := by
  let c := read (fun x => (T x).ids) e (fun x => (D x).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  apply Runs.sumN
  apply Scan.map h.ids
  exact (((hi.room h.data.capture).level.divZ (.const 256)
    (fun _ => by decide)).group ha.capture).absZ

theorem HasSchedule.positionDepth (h : HasSchedule e D T) (ha : Runs e a) :
    Runs e (fun x => (D x).positionDepth (T x) (a x)) :=
  ((Runs.const 2).times (h.positionSpan ha)).plus (.const 1)

theorem HasSchedule.positionCap (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hv : HasPlan e V) (ht : HasEntries e D H) (c d : ℕ) :
    Runs e (fun x => (D x).positionCap (T x) (r x) (a x) (V x) (H x) c d) := by
  have hp := h.positionRange hv hr ha (h.positionSpan ha)
  have hc := h.data.boxBound Quantitative.Cutoff.η hp.length c d
  exact ((((Runs.const (bits (0 : ℚ))).plus (ht.matrix h.times).length).plus
    h.positionArrivals.length).plus hp.length).plus hc

variable (ok : ∀ x, 2*r x < (D x).X.capacity)

theorem HasSchedule.positionAdvance (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hv : HasPlan e V) (hi : Runs e l)
    (ht : HasMatrix e D m (fun x =>
      (D x).positionCurrent (T x) (r x) (ok x) (a x) (V x) (H x) (l x))) :
    Runs e (fun x => (D x).positionLive (T x) (r x) (ok x) (a x) (V x) (H x) (l x+1)) := by
  have hg : Runs e (fun x => (D x).positionStage (T x) (a x) (l x)) :=
    (h.positionSpan ha).intCast.subZ hi.intCast
  have prev : HasEntries e D _ := ht.entries h.data (fun x => (D x).positionFixed (T x) (r x) (ok x) (a x) (V x) (H x) (l x))
  have next : HasEntries e D _ := h.positionNext hr ha hg hv prev (fun x => (ok x).le)
  have hn : HasEntries e D _ := (next.matrix h.times).cache h.data
  apply (hn.matrix h.times).congr
  intro x
  simp only [Source.positionLive,Source.positionSucc]


theorem HasSchedule.positionPositive (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hv : HasPlan e V) (ht : HasEntries e D H) (ok : ∀ x, 2*r x < (D x).X.capacity) :
    HasEntries e D (fun x => Layer.positiveTable (T x) (r x) (ok x) (a x) (V x) (H x)) := by
  obtain ⟨c,b,rate⟩ := fill_rate
  have size := h.data.tableSize h.times (h.positionCap hr ha hv ht c b)
  let J := fun x => (D x).positionCurrent (T x) (r x) (ok x) (a x) (V x) (H x)
  have he : (fun x => J x ((D x).positionDepth (T x) (a x))) =
      (fun x => Layer.positiveTable (T x) (r x) (ok x) (a x) (V x) (H x)) :=
    funext fun x => (D x).positionComplete (T x) (r x) (ok x) (a x) (V x) (H x)
  rw [← he]
  apply h.evaluateTable ht J _ _ (h.positionDepth ha) size
  · exact fun x => (D x).positionInitial (T x) (r x) (ok x) (a x) (V x) (H x)
  · exact fun x => (D x).positionFixed (T x) (r x) (ok x) (a x) (V x) (H x)
  · exact fun x => (D x).positionLive_bits (T x) (r x) (ok x) (a x) (V x) (H x) rate
  · intro Γ A _ p z k i hi hm
    exact (h.base p k).positionAdvance (H := fun y => H (p y)) (V := fun y => V (p y)) (fun y => ok (p y))
      (hr.base (p := p) k) (ha.base (p := p) k) (hv.base p k) hi hm

end SAP.Runtime
