/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeRoll
public import SAP.CellsTimeEntry
public import SAP.RuntimeIteration

@[expose] public section

/-! Computing the next interval matrix from the previous one, with a uniform address-length bound. -/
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

theorem HasMatrix.entries (h : HasMatrix e D m H) (hd : HasInput e D)
    (fix : ∀ x, Layer.cache (m x) (H x) = H x) :
    HasEntries e D H := by
  have he : (fun x => Layer.cache (m x) (H x)) = H := funext fix
  have hc : HasEntries e D (fun x => Layer.cache (m x) (H x)) := h.cache hd
  rw [he] at hc
  exact hc

theorem HasSchedule.span (h : HasSchedule e D T) (ha : Runs e a) :
    Runs e (fun x => Layer.span (T x) (a x)) :=
  h.data.span T h.ids ha

theorem HasSchedule.depth (h : HasSchedule e D T) (ha : Runs e a) :
    Runs e (fun x => (D x).depth (T x) (a x)) :=
  ((Runs.const 2).times (h.span ha)).plus (.const 1)

theorem HasSchedule.cap (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (ht : HasEntries e D H) (c d : ℕ) :
    Runs e (fun x => (D x).cap (T x) (r x) (a x) (H x) c d) := by
  have hp := h.panelRange hr ha (h.span ha)
  have hc := h.data.boxBound Quantitative.Cutoff.η hp.length c d
  exact (((Runs.const (bits (0 : ℚ))).plus (ht.matrix h.times).length).plus
    h.arrivals.length).plus hc

variable (ok : ∀ x, 2*r x < (D x).X.capacity)

theorem HasSchedule.advanceTable (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hi : Runs e l)
    (ht : HasMatrix e D m (fun x =>
      (D x).current (T x) (r x) (ok x) (a x) (H x) (l x))) :
    Runs e (fun x => (D x).liveTable (T x) (r x) (ok x) (a x) (H x) (l x+1)) := by
  have hg : Runs e (fun x => (D x).stage (T x) (a x) (l x)) :=
    (h.span ha).intCast.subZ hi.intCast
  have prev : HasEntries e D _ := ht.entries h.data (fun x => (D x).fixed (T x) (r x) (ok x) (a x) (H x) (l x))
  have next : HasEntries e D _ := h.nextEntries hr ha hg prev (fun x => (ok x).le)
  have hn : HasEntries e D _ := (next.matrix h.times).cache h.data
  apply (hn.matrix h.times).congr
  intro x
  simp only [Source.liveTable,Source.next]

end SAP.Runtime
