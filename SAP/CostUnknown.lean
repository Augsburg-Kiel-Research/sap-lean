/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowBodies
public import SAP.QuantitativeTimeShadowRead
public import SAP.QuantitativeTimeConstant

@[expose] public section

/-! The four trials which do not fix either boundary row. In the second
trial both the task data and the eligibility bits are transported to the
expanded label set before projection to the original instance. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Cutoff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

theorem permission (h : HasInput e D) (k : ℕ) :
    HasTab e D (fun x => permit (D x).X k) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hs : Jobs c (fun u => D u.w) (fun u => smallInput (D u.w).X k) := (small h k).capture
  exact h.tab _ (hs.has HasJobs.item)

theorem unknown (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => unknownMenu (D x).X k (clock (D x))) := by
  have ht := timing h
  have hs := small h k
  have hp := permission h k
  have ha := ht.weak hp
  have hb := shadowCap h (k := fun x => permit (D x).X k)
    ((timing (shadowInput h)).weak (shadowPermission h hp))
  exact ha.cons (hb.cons ((ht.constant hs).cons (hs.cut h (2^27)).single))

end SAP.Runtime.Low
