/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeStates
public import SAP.QuantitativeTimeExtrema

@[expose] public section

/-! Computing both open-height limits on each guessed edge. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

variable {j' : ∀ x, (D x).Label} {u : ∀ x, Answer (D x).Label}

theorem HasTile.lo (h : HasTile e D i) (hd : HasInput e D) :
    Runs e (fun x => Time.lo (D x).X (i x)) := by
  let c := visit e D (fun x => (i x).a.tasks)
  have hc : HasAnswer c (fun u => D u.w) (fun u => (i u.w).a) := h.jobs.capture
  have hh := HasSet.filter (tasks h.jobs hd) (fun x j => (i x).a.addr j = 0) ((hc.addr Jobs.item).equal (.const 0))
  exact Rationals.maximum (HasSet.insert (Jobs.reals hh _ Jobs.item.height) (.const 0))
    (fun _ => insert_nonempty _ _)

theorem HasTile.hi (h : HasTile e D i) (hd : HasInput e D) :
    Runs e (fun x => Time.hi (D x).X (i x)) := by
  let c := visit e D (fun x => (i x).a.tasks)
  have hc : HasAnswer c (fun u => D u.w) (fun u => (i u.w).a) := h.jobs.capture
  let s := fun x => (i x).a.tasks.filter (fun j => (i x).a.addr j ≠ 0)
  have hh : Jobs e D s := HasSet.filter (tasks h.jobs hd) _
    ((hc.addr Jobs.item).equal (.const 0)).compl
  have ha : HasAnswer (visit e D s) (fun u => D u.w) (fun u => (i u.w).a) := h.jobs.capture
  exact Rationals.minimum (HasSet.insert (hh.reals _ (ha.addr Jobs.item)) hd.capacity)
    (fun _ => insert_nonempty _ _)

theorem HasTile.meets (h : HasTile e D i) (hj : HasJob e D j') :
    Runs e (fun x => decide (Time.meets (D x).X (j' x) (i x))) :=
  (hj.start.lt h.snd.fst).conj (h.fst.lt hj.stop)

theorem HasTile.openAt (h : HasTile e D i) (hd : HasInput e D) (hl : Runs e l) :
    Runs e (fun x => decide (Time.openAt (D x).X (l x) (i x))) :=
  ((h.lo hd).le hl).conj (hl.le (h.hi hd))

attribute [local instance 2100] Finset.decidableDforallFinset

theorem HasTile.supports (h : HasTile e D i) (hd : HasInput e D) (hu : HasAnswer e D u) :
    Runs e (fun x => decide (Time.supports (D x).X (u x) (i x))) := by
  let c := visit e D (fun x => (u x).tasks)
  have hi : HasTile c (fun v => D v.w) (fun v => i v.w) := h.capture
  have hh : HasAnswer c (fun v => D v.w) (fun v => u v.w) := hu.capture
  have hl := hh.addr Jobs.item
  unfold Time.supports
  have hx := HasSet.forallMem (tasks hu hd) (fun x j => Time.meets (D x).X j (i x) →
    Time.openAt (D x).X ((u x).addr j) (i x) ∧
    Time.openAt (D x).X ((u x).addr j + (D x).X.height j) (i x))
    ((hi.meets Jobs.item).imp
      ((hi.openAt hd.capture hl).conj (hi.openAt hd.capture (hl.add Jobs.item.height))))
  apply hx.congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

end Low

end SAP.Runtime
