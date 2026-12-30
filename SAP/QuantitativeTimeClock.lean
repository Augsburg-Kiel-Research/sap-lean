/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeCut
public import SAP.RuntimeBest
public import SAP.CellsTimeFirst

@[expose] public section

/-! A uniform interface for the schedules used by the low-tall comparison. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}

abbrev clock (D : Source) := Fixed.schedule D.X D.ids D.nodup D.all

structure Timing (e : Ω → R) (D : Ω → Source) {m : Ω → ℕ}
    (T : ∀ x, Schedule (D x).X (m x)) : Prop where
  data : HasInput e D
  times : Runs e m
  ids : HasJobs e D (fun x => (T x).ids)
  first : HasTab e D (fun x => (T x).first)
  last : HasTab e D (fun x => (T x).last)

theorem Timing.pull (h : Timing e D T) {Γ : Type 1} {A : Type} [Code A]
    (p : Γ → Ω) {z : Γ → A} (hz : Runs z (fun y => e (p y))) :
    Timing z (fun y => D (p y)) (fun y => T (p y)) :=
  ⟨h.data.base hz,h.times.base hz,h.ids.base hz,h.first.base hz,h.last.base hz⟩

theorem Timing.capture (h : Timing e D T) {I : Ω → Type} {l : ∀ x, List (I x)}
    {A : Type} [Code A] {a : ∀ x, I x → A} :
    Timing (read l e a) (fun u => D u.w) (fun u => T u.w) :=
  h.pull Cursor.w (Runs.input _).fst

theorem timing (h : HasInput e D) : Timing e D (fun x => clock (D x)) := by
  refine ⟨h,h.card,?_,h.tab _ (HasInput.rank h.capture HasJobs.item.start),
    h.tab _ ((HasInput.rank h.capture HasJobs.item.stop).subN (.const 1))⟩
  apply (Scan.sort h.ids (fun x i => -(Fixed.rank (D x).X ((D x).X.start i):ℚ))
    (HasInput.rank h.capture HasJobs.item.start).cast.neg).congr
  intro x
  simp [clock,Fixed.schedule]

theorem Timing.config (h : Timing e D T) (hs : Jobs e D s)
    (hp : Runs e (fun x => (p x).w)) :
    HasConfig e D (fun x => Uniform.config (T x) (p x) (s x)) := by
  refine ⟨h.data,h.times,⟨1,fun _ => rfl⟩,⟨Uniform.ε / 32,by norm_num [Uniform.ε],
    by norm_num [Uniform.ε],fun _ => rfl⟩,.const 0,?_,h.ids,h.first,h.last,?_,?_⟩
  · exact (((Runs.const 2).plus h.data.card).plus h.times).plus (.const 1)
  · exact (Runs.const 1).columns _ hp.capture
  · intro Γ A _ b z hz i c hi hc
    exact Jobs.has (hs.base (p := b) hz) hi

end Low

end SAP.Runtime
