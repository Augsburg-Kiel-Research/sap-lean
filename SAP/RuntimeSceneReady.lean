/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneValid

@[expose] public section

/-! # Pairwise consistency and ordinary sweep transitions -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {i j : ∀ x, (D x).Label} {n : Ω → ℕ}
    {f : ∀ x, Scene.Frame (D x).Label} {d : ∀ x, TallTag (D x).Label}
    {z z' : ∀ x, Crossing (D x).Label}

variable {a : Ω → ℕ} {g : Ω → ℤ} {v w : Ω → ℚ}

theorem Runs.sceneLevel (ha : Runs e a) (hg : Runs e g) :
    Runs e (fun x => Scene.level (a x) (g x)) :=
  ((hg.first ha).scaleZ (.const 8)).pow2

theorem Runs.cutoff (ha : Runs e a) (hg : Runs e g) :
    Runs e (fun x => Scene.cutoff (a x) (g x)) :=
  (ha.sceneLevel hg).div (.const (2^1000))

namespace HasScene

theorem fits (h : HasScene e D J) (hf : HasView e D f) (hd : HasTall e D d) (hz : HasActor e D z) :
    Runs e (fun x => decide ((f x).Fits (J x).T (J x).M (d x) (z x))) := by
  have hi := hz.tag.id
  have hh := h.here hi hf.t
  apply Runs.asDecision (fun x => Scene.Frame.fits_iff ..)
  refine Runs.conj (hi.eq hd.id).compl ?_
  refine Runs.conj (hh.imp ((hz.tag.label.fst.add hi.height).le hd.label.fst)) ?_
  exact hh.imp ((h.close hd.id hi).imp (hf.slack.le ((h.residual hd.id).sub hi.height)))

theorem stacked (h : HasScene e D J) (hf : HasView e D f) (hz : HasActor e D z)
    (ht : HasActor e D z') :
    Runs e (fun x => decide ((f x).Stacked (J x).T (J x).M (z x) (z' x))) := by
  have hi := hz.tag.id
  have hj := ht.tag.id
  have hu := hz.tag.label.fst
  have hv := ht.tag.label.fst
  have he := hi.eq hj
  refine Runs.conj (he.imp (Runs.embEq (fun x => (D x).actor) hz ht)) ?_
  refine he.compl.imp ((h.here hi hf.t).imp ((h.here hj hf.t).imp ?_))
  refine Runs.conj (((hu.add hi.height).le hv).disj ((hv.add hj.height).le hu)) ?_
  exact h.query.test.imp ((hi.height.le hj.height).imp
    (hi.height.le (ht.tag.label.snd.snd.div (.const (2^100)))))

theorem valid (h : HasScene e D J) (hf : HasView e D f) :
    Runs e (fun x => decide ((f x).Valid (J x).T (J x).R (J x).M)) := by
  let c := setRead (fun x => (f x).tall) e (fun x => (D x).mark)
  let r := setRead (fun x => (f x).floor) e (fun x => (D x).actor)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hr : HasScene r (fun u => D u.w) (fun u => J u.w) := h.capture
  have ht : HasView c (fun u => D u.w) (fun u => f u.w) := hf.capture
  have hu : HasView r (fun u => D u.w) (fun u => f u.w) := hf.capture
  apply Runs.asDecision (fun x => Scene.Frame.valid_iff ..)
  refine Runs.conj (hf.t.ltN h.times) ?_
  refine Runs.conj (hf.slack.le h.radius) ?_
  refine Runs.conj (hf.tall.card.leN (.const 1)) ?_
  refine Runs.conj ((hf.tall.eq HasSet.empty).imp ((hf.slack.equal h.radius).conj
    (Runs.embEq (fun _ => meterKey) hf.reading (.const (meterKey none))))) ?_
  refine Runs.conj (hf.tall.forallMem _ (hc.tallValid ht HasTall.item)) ?_
  refine Runs.conj (hf.floor.forallMem _ (hr.actorValid hu HasActor.item)) ?_
  refine Runs.conj ?_ ?_
  · apply hf.tall.forallMem
    apply ht.floor.forallMem
    exact hc.capture.fits ht.capture HasTall.item.capture HasActor.item
  apply hf.floor.forallMem
  apply hu.floor.forallMem
  exact hr.capture.stacked hu.capture HasActor.item.capture HasActor.item

theorem ready (h : HasScene e D J) (hf : HasView e D f) (hv : Runs e v)
    (hw : Runs e w) (hg : Runs e g) :
    Runs e (fun x => decide (Scene.ready (J x) (v x) (w x) (g x) (f x))) := by
  refine Runs.conj (h.valid hf) ?_
  refine Runs.conj (Runs.asDecision (fun x => Finset.card_pos.symm)
    ((Runs.const 0).ltN hf.tall.card)) ?_
  refine Runs.conj (hw.le hf.slack) ?_
  refine Runs.conj (hf.slack.lt (h.shift.sceneLevel (hg.addZ (.const 1)))) ?_
  apply hf.floor.forallMem
  exact hv.capture.le HasActor.item.tag.id.height

end HasScene
end SAP.Runtime
