/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneTests

@[expose] public section

/-! # Validation of the local tall record and crossing tags -/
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

namespace HasScene

theorem tallValid (h : HasScene e D J) (hf : HasView e D f) (hd : HasTall e D d) :
    Runs e (fun x => decide ((d x).Valid (J x).T (J x).R (J x).M (f x))) := by
  have ha := hd.label.fst
  have hb := hd.label.snd.fst
  have hv := hd.label.snd.snd
  have hr := h.residual hd.id
  have hu := hv.div (.const (2^154))
  apply Runs.asDecision (fun x => TallTag.valid_iff ..)
  refine Runs.conj ((h.tallSet hd.id).mem hd.label) ?_
  refine Runs.conj (h.here hd.id hf.t) ?_
  refine Runs.conj (h.here hd.id hd.witness) ?_
  refine Runs.conj (((Runs.const 0).le ha).conj ((ha.le hr).conj (hr.le h.radius))) ?_
  refine Runs.conj ((hu.le ha).conj (hu.le (hr.sub ha))) ?_
  refine Runs.conj (((hr.div (.const (2^96))).le hb).conj (hb.le hr)) ?_
  refine Runs.conj (((Runs.const 0).le hv).conj ((hv.le hf.slack).conj (hf.slack.le hr))) ?_
  refine Runs.conj ((hf.t.equal hd.witness).imp (hf.slack.equal hv)) ?_
  refine Runs.conj (Runs.embEq (fun _ => meterKey) hf.reading (hb.min hf.slack).single) ?_
  refine Runs.disj (hf.slack.equal hr) ?_
  let c := setRead (fun x => (f x).floor) e (fun x => (D x).actor)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have ht : HasActor c (fun u => D u.w) (fun u => u.item) := HasActor.item
  apply hf.floor.existsMem
  exact (hc.here ht.tag.id hf.t.capture).conj
    ((hc.close hd.id.capture ht.tag.id).conj ((hr.capture.sub ht.tag.id.height).equal hf.slack.capture))

theorem actorValid (h : HasScene e D J) (hf : HasView e D f) (hz : HasActor e D z) :
    Runs e (fun x => decide ((z x).Valid (J x).T (J x).R (J x).M (f x))) := by
  have hi := hz.tag.id
  have ha := hz.tag.label.fst
  have hb := hz.tag.label.snd.fst
  have hv := hz.tag.label.snd.snd
  have ht := ha.add hi.height
  have hn := hf.t.plus (.const 1)
  apply Runs.asDecision (fun x => Crossing.valid_iff ..)
  refine Runs.conj ((h.floorSet hi).mem hz.tag.label) ?_
  refine Runs.conj (hz.tag.birth.leN (h.first.apply hi)) ?_
  refine Runs.conj (((h.last.apply hi).ltN hz.tag.death).conj (hz.tag.death.leN h.times)) ?_
  refine Runs.conj (h.here hi hz.tag.witness) ?_
  refine Runs.conj (((Runs.const 0).le ha).conj ((ht.le h.radius).conj (ht.le hb))) ?_
  refine Runs.conj (((hv.div (.const (2^154))).le ha).conj
    ((ha.le hv).conj (hb.le ((Runs.const 2).mul hi.height)))) ?_
  refine Runs.conj (((Runs.const 0).le hv).conj (hv.le hf.slack)) ?_
  refine Runs.conj (((Runs.const 9).mul hv).le hi.height) ?_
  refine Runs.conj ((hf.t.equal hz.tag.witness).imp ((hf.slack.equal hv).conj ?_)) ?_
  · let c := setRead (fun x => (f x).tall) e (fun x => (D x).mark)
    have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
    have hu : HasTall c (fun u => D u.w) (fun u => u.item) := HasTall.item
    apply hf.tall.existsMem
    exact (hc.close hu.id hi.capture).conj (((hc.residual hu.id).sub hi.height.capture).equal hv.capture)
  refine Runs.conj ((hz.tag.birth.equal hf.t).imp (Runs.conj ?_
    (((Runs.const 0).ltN hf.t).imp (hi.reaches hf.previous)))) ?_
  · apply Runs.embEq (fun _ => tagKey) hz.before.fst
    exact Runs.embIf (fun _ => tagKey) (hf.t.equal (.const 0))
      (.const (tagKey none)) (hf.t.subN (.const 1)).single
  refine Runs.conj ((hz.tag.death.equal hn).imp (Runs.conj ?_
    ((hn.ltN h.times).imp (hi.reaches hf.following)))) ?_
  · apply Runs.embEq (fun _ => tagKey) hz.after.snd
    exact Runs.embIf (fun _ => tagKey) (hn.equal h.times) (.const (tagKey none)) hn.single
  refine Runs.conj ((hz.tag.birth.leN hf.t).conj (hf.t.ltN hz.tag.death)) ?_
  refine Runs.conj (hz.joins hf) ?_
  refine Runs.conj ((hf.t.equal (h.first.apply hi)).imp
    (Runs.embEq (fun _ => replyKey) hz.reply hz.tag.head)) ?_
  refine Runs.conj ((hf.t.equal (h.last.apply hi)).imp
    (Runs.embEq (fun _ => replyKey) hz.reply hz.tag.tail)) ?_
  exact (h.here hi hf.t).compl.imp (hi.reaches hf.reading).compl

end HasScene
end SAP.Runtime
