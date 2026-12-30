/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEdges

@[expose] public section

/-! Feasibility tests for each route edge. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Path.Sweep
set_option synthInstance.maxSize 512
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}

theorem HasEdge.test (hv : HasEdge e D v) (ht : Timing e D T) (hk : HasTab e D k) :
    Runs e (fun x => decide (Path.Sweep.test (T x) (k x) (v x))) := by
  let l := fun x => Path.Sweep.live (v x)
  let c := visitC e D l
  let d := fun u : Cursor (fun x => ordered (mark (D x)) (l x)) => D u.w
  have hh : Timing c d (fun u => T u.w) := ht.capture
  have hi : HasChoice c d (fun u => u.item) := Choices.item
  have hg : HasTab c d (fun u => k u.w) := hk.capture
  have hs : Choices c d (fun u => l u.w) := hv.live.capture
  let t := visitC c d (fun u => l u.w)
  have hj : HasChoice t (fun u => d u.w) (fun u => u.item) := Choices.item
  have hm : HasChoice t (fun u => d u.w) (fun u => u.w.item) := hi.capture
  unfold Path.Sweep.test
  refine Runs.conj (hv.time.ltN ht.times) (Runs.conj (hv.level.le ht.data.capacity)
    (Runs.conj ((Runs.const 0).le hv.level)
      (Runs.conj (HasSet.forallMem hv.live _ ?_)
        (HasSet.forallMem hv.live _ (HasSet.forallMem hs _ ?_)))))
  · exact ((hg.apply hi.job).equal (.const false)).conj
      (((hh.first.apply hi.job).leN hv.time.capture).conj
      ((hv.time.capture.leN (hh.last.apply hi.job)).conj
      (((Runs.const 0).le hi.snd).conj
      ((hi.snd.add hi.job.height).le (hh.data.capacity.sub hv.level.capture)))))
  · have ne : Runs t (fun u => decide (u.w.item ≠ u.item)) := by
      apply (hm.equal hj).compl.congr
      intro u
      apply Bool.eq_iff_iff.mpr
      simp
    exact ne.imp ((hm.job.eq hj.job).compl.conj
      (((hm.snd.add hm.job.height).le hj.snd).disj
       ((hj.snd.add hj.job.height).le hm.snd)))

end Low

end SAP.Runtime
