/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneReply

@[expose] public section

/-! # Survey reconstruction and the finite anchor queries -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {v : Ω → ℚ} {g : Ω → ℤ} {l u : Ω → ℕ}
    {P B : ∀ x, Scene.Fence (D x).Label}
    {i j : ∀ x, (D x).Label} {f : ∀ x, Scene.FloorTag (D x).Label}
    {W : ∀ x, Survey (D x).Label} {z : ∀ x, Block (D x).Label}
    {y : ∀ x, Reading (D x).Label}


abbrev HasSurvey (e : Ω → R) (D : Ω → Source) (W : ∀ x, Survey (D x).Label) :=
  Runs e (fun x => (D x).survey (W x))

abbrev HasBlock (e : Ω → R) (D : Ω → Source) (z : ∀ x, Block (D x).Label) :=
  Runs e (fun x => (D x).block (z x))

abbrev HasReading (e : Ω → R) (D : Ω → Source) (y : ∀ x, Reading (D x).Label) :=
  Runs e (fun x => (D x).reading (y x))

theorem HasScene.response (h : HasScene e D J) (hp : HasFence e D P) (hb : HasFence e D B)
    (hl : Runs e l) (hu : Runs e u) (hf : HasBody e D f) :
    Runs e (fun x => (D x).response (Scene.response (J x).T (l x) (u x) (P x) (B x) (f x))) := by
  have a := (h.first.apply hf.id).ltN hl
  have b := hu.ltN (h.last.apply hf.id)
  refine hf.id.pair (Runs.pair ?_ ?_)
  · exact Runs.embIf (fun _ => replyKey) a
      (HasReply.initial (hp.retrieve hf.id) hl hu) (HasReply.restrict hf.head hl hu)
  exact Runs.embIf (fun _ => replyKey) b
    (HasReply.final (hb.retrieve hf.id) hl hu) (HasReply.restrict hf.tail hl hu)

theorem HasScene.decode (h : HasScene e D J) (hp : HasFence e D P) (hb : HasFence e D B)
    (hl : Runs e l) (hu : Runs e u) (hg : Runs e g) :
    HasSurvey e D (fun x => Scene.decode (J x).T (l x) (u x) (J x).a (g x) (P x) (B x)) := by
  have hv := h.shift.sceneLevel hg
  have t := (hp.tall.union hb.tall).filter (fun x f => f.label.v < Scene.level (J x).a (g x))
    (HasTall.item.label.snd.snd.lt hv.capture)
  let c := setRead (fun x => (P x).tags ∪ (B x).tags) e (fun x => (D x).body)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have ht : HasBody c (fun u => D u.w) (fun u => u.item) := HasBody.item
  have s := (hp.tags.union hb.tags).filter (fun x f => f.label.u < Scene.level (J x).a (g x) ∧
    atWindow (J x).T (l x) (u x) f.id) ((ht.label.snd.snd.lt hv.capture).conj
    (((hc.first.apply ht.id).leN hu.capture).conj (hl.capture.leN (hc.last.apply ht.id))))
  refine Runs.pair (t.image (b := fun x => (D x).key) (fun _ => TallTag.id) HasTall.item.id) ?_
  apply HasSet.image s (b := fun x => (D x).response)
  exact h.capture.response hp.capture hb.capture hl.capture hu.capture HasBody.item

theorem Runs.minNat (hl : Runs e l) (hu : Runs e u) :
    Runs e (fun x => Min.min (l x) (u x)) :=
  ((hl.leN hu).branch hl hu).congr fun _ => by rw [min_def]

theorem Runs.maxNat (hl : Runs e l) (hu : Runs e u) :
    Runs e (fun x => Max.max (l x) (u x)) :=
  ((hl.leN hu).branch hu hl).congr fun _ => by rw [max_def]

theorem HasScene.anchor (h : HasScene e D J) (hl : Runs e l) (hu : Runs e u)
    (hi : HasJob e D i) (hj : HasJob e D j) :
    Runs e (fun x => Scene.anchor (J x).T (l x) (u x) (i x) (j x)) :=
  ((h.first.apply hi).leN hl).branch (hl.maxNat (h.first.apply hj)) (hu.minNat (h.last.apply hj))

theorem HasSurvey.tall (hw : HasSurvey e D W) :
    Low.Jobs e D (fun x => (W x).tall) := hw.fst

theorem HasSurvey.floor (hw : HasSurvey e D W) :
    HasSet e (fun x => (D x).response) (fun x => (W x).floor) := hw.snd

theorem HasScene.ask (h : HasScene e D J) (hw : HasSurvey e D W) (hl : Runs e l)
    (hu : Runs e u) (hi : HasJob e D i) :
    Runs e (fun x => decide ((W x).ask (J x).T (l x) (u x) (i x))) := by
  let c := setRead (fun x => (W x).tall) e (fun x => (D x).key)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hs : HasSurvey c (fun u => D u.w) (fun u => W u.w) := hw.capture
  have ha : HasJob c (fun u => D u.w) (fun u => u.item) := HasSet.item
  have hk : HasJob c (fun u => D u.w) (fun u => i u.w) := hi.capture
  apply hw.tall.existsMem
  refine Runs.conj (hk.meet ha) ?_
  let r := setRead (fun t : Cursor (fun x => ordered (D x).key (W x).tall) =>
    (W t.w).floor) c (fun t => (D t.w).response)
  have hr : HasScene r (fun u => D u.w.w) (fun u => J u.w.w) := hc.capture
  have hj : HasJob r (fun u => D u.w.w) (fun u => u.item.1) := (Runs.item _ _ _).fst
  have he := hr.anchor hl.capture.capture hu.capture.capture ha.capture hj
  have hp := ((hc.first.apply ha).leN hl.capture)
  have ht : HasReply r (fun u => if (J u.w.w).T.first u.w.item ≤ l u.w.w then u.item.2.1
      else u.item.2.2) :=
    Runs.embIf (fun _ => replyKey) hp.capture (Runs.item _ _ _).snd.fst (Runs.item _ _ _).snd.snd
  apply hs.floor.existsMem
  exact (HasJob.meet hk.capture hj).conj
    (ht.yes ((h.first.apply hi).capture.capture.minNat he)
      ((h.last.apply hi).capture.capture.maxNat he))

end SAP.Runtime
