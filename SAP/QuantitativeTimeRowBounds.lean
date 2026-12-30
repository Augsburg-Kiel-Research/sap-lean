/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeExtrema

@[expose] public section

/-! Computing both window endpoints against a guessed row assignment. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

variable {a : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label}

theorem row_lower (hd : HasInput e D) (ha : HasAnswer e D a) (hi : HasJob e D i) :
    Runs e (fun x => Rows.lower (D x).X (a x) (i x)) := by
  let c := visit e D (fun x => (a x).tasks)
  have hk : HasJob c (fun u => D u.w) (fun u => i u.w) := hi.capture
  have hj : HasJob c (fun u => D u.w) (fun u => u.item) := Jobs.item
  have hb : HasAnswer c (fun u => D u.w) (fun u => a u.w) := ha.capture
  have ht := HasSet.filter (tasks ha hd)
    (fun x j => (D x).X.Meet (i x) j ∧ (a x).addr j = 0)
    ((hk.meet hj).conj ((hb.addr hj).equal (.const 0)))
  unfold Rows.lower
  refine Rationals.maximum (HasSet.insert (Jobs.reals ht _ ?_) (.const 0)) _
  exact Jobs.item.height

theorem lower_tab (hd : HasInput e D) (ha : HasAnswer e D a) :
    HasTab e D (fun x => Rows.lower (D x).X (a x)) :=
  hd.tab _ (row_lower hd.capture ha.capture HasJobs.item)


theorem row_upper (hd : HasInput e D) (ha : HasAnswer e D a) (hi : HasJob e D i) :
    Runs e (fun x => Rows.upper (D x).X (a x) (i x)) := by
  let c := visit e D (fun x => (a x).tasks)
  have hk : HasJob c (fun u => D u.w) (fun u => i u.w) := hi.capture
  have hj : HasJob c (fun u => D u.w) (fun u => u.item) := Jobs.item
  have hb : HasAnswer c (fun u => D u.w) (fun u => a u.w) := ha.capture
  have ht := HasSet.filter (tasks ha hd)
    (fun x j => (D x).X.Meet (i x) j ∧ (a x).addr j ≠ 0)
    ((hk.meet hj).conj ((hb.addr hj).equal (.const 0)).compl)
  unfold Rows.upper
  refine Rationals.minimum (HasSet.insert (Jobs.reals ht _ ?_) hd.capacity) _
  let t := fun x => (a x).tasks.filter (fun j => (D x).X.Meet (i x) j ∧ (a x).addr j ≠ 0)
  have hv : HasAnswer (visit e D t) (fun u => D u.w) (fun u => a u.w) := ha.capture
  exact hv.addr Jobs.item

theorem upper_tab (hd : HasInput e D) (ha : HasAnswer e D a) :
    HasTab e D (fun x => Rows.upper (D x).X (a x)) :=
  hd.tab _ (row_upper hd.capture ha.capture HasJobs.item)

end Low

end SAP.Runtime
