/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeShadowData

@[expose] public section

/-! Mapping the answer on the enlarged label set back to the original instance. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Rows.Shadow
attribute [local instance] Path.Board.choiceOrder
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

variable {i : ∀ x, ShadowOrd (D x)}
    {k : ∀ x, (D x).Label → Bool} {b : ∀ x, Answer (ShadowOrd (D x))}


theorem shadowOriginal (h : HasInput e D) {j : ∀ x, (D x).Label} (hj : HasJob e D j) :
    HasJob e (fun x => shadow (D x)) (fun x => original (j x)) := by
  have hi : HasShadow e D (fun x => original (j x)) :=
    (Runs.const 0).pair (hj.pair (.const []))
  have hg := Scan.idxOf (shadowList h) (fun x => (shadowRecord (D x)).injective)
    (i := fun x => original (j x)) hi
  exact hi.row.pair hg

theorem shadowProject (h : HasInput e D)
    (hb : HasAnswer e (fun x => shadow (D x)) b) :
    HasAnswer e D (fun x => project (b x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasInput c (fun u => D u.w) := h.capture
  have ha : HasAnswer c (fun u => shadow (D u.w)) (fun u => b u.w) := hb.capture
  apply h.tab
  apply (ha.entry (shadowOriginal hc HasJobs.item)).congr
  intro u
  simp [project]
  rfl

theorem shadowCap (h : HasInput e D)
    (hb : HasAnswer e (fun x => shadow (D x))
      (fun x => @Path.Sweep.weak (shadow (D x)).Label (sortOrder (shadow (D x))) (shadow (D x)).fin
        (shadow (D x)).X _ (clock (shadow (D x))) (allow (k x)))) :
    HasAnswer e D (fun x => cap (D x).X (k x)) := by
  apply (shadowProject h hb).congr
  intro x
  dsimp only [cap]
  rw [shadowOrder]
  rfl

end Low

end SAP.Runtime
