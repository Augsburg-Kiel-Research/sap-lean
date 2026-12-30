/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeCrop
public import SAP.CellsTinyBase

@[expose] public section

/-! The compressed input schedule and the job subset for any queried interval. -/
namespace SAP.Runtime
open Cells


open Tiny.Layer
variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {U : ∀ x, Finset (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}

abbrev Source.schedule (D : Source) := Board.clock D.X D.ids D.nodup D.all

structure HasSchedule (e : Ω → R) (D : Ω → Source) {m : Ω → ℕ}
    (T : ∀ x, Schedule (D x).X (m x)) : Prop where
  data : HasInput e D
  times : Runs e m
  ids : HasJobs e D (fun x => (T x).ids)
  first : HasTab e D (fun x => (T x).first)
  last : HasTab e D (fun x => (T x).last)

theorem HasSchedule.base (h : HasSchedule e D T) (p : Γ → Ω) {r : Γ → S}
    (k : Runs r (fun x => e (p x))) :
    HasSchedule r (fun x => D (p x)) (fun x => T (p x)) :=
  ⟨h.data.base (p := p) k,h.times.base (p := p) k,h.ids.base (p := p) k,
    h.first.base (p := p) k,h.last.base (p := p) k⟩

theorem HasSchedule.capture (h : HasSchedule e D T) {I : Ω → Type} {v : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasSchedule (read v e a) (fun u => D u.w) (fun u => T u.w) :=
  h.base Cursor.w (Runs.input _).fst

theorem HasInput.schedule (h : HasInput e D) :
    HasSchedule e D (fun x => (D x).schedule) := by
  refine ⟨h,h.card,h.ids.arrivals.rev,?_,?_⟩
  · apply h.tab
    exact HasInput.rank h.capture HasJobs.item.start
  · apply h.tab
    exact (HasInput.rank h.capture HasJobs.item.stop).subN (.const 1)

theorem HasSchedule.contained (h : HasSchedule e D T) (hl : Runs e l) (hu : Runs e u)
    (hi : HasJob e D i) :
    Runs e (fun x => decide (Tiny.Layer.contained (T x) (l x) (u x) (i x))) :=
  (hl.leN (h.first.apply hi)).conj ((h.last.apply hi).ltN hu)

theorem HasSchedule.subset (h : HasSchedule e D T) (hl : Runs e l) (hu : Runs e u) :
    HasSubset e D (fun x => Finset.univ.filter (Tiny.Layer.contained (T x) (l x) (u x))) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  apply h.data.tab
  apply (hc.contained hl.capture hu.capture HasJobs.item).congr
  intro t
  simp

end SAP.Runtime
