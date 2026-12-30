/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeScenePalette

@[expose] public section

/-! # Reading a slot and computing its permissions and offers -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


open Quantitative.Path.Sweep (Here)
variable {v : Ω → ℚ} {g : Ω → ℤ} {l u : Ω → ℕ}
    {P B : ∀ x, Scene.Fence (D x).Label}
    {i j : ∀ x, (D x).Label} {f : ∀ x, Scene.FloorTag (D x).Label}
    {W : ∀ x, Survey (D x).Label} {z : ∀ x, Block (D x).Label}
    {y : ∀ x, Reading (D x).Label}

variable {a : ∀ x, Scene.Frame (D x).Label} {n : Ω → ℕ} {p : Ω → Cell}
    {o : ∀ x, Option (Block (D x).Label)}

theorem HasScene.replay (h : HasScene e D J) (hp : HasFence e D P) (hb : HasFence e D B)
    (hv : Runs e v) (hn : Runs e n) :
    HasReading e D (fun x => Scene.read (J x).T (P x) (B x) (v x) (n x)) := by
  let c := setRead (fun x => (P x).tall ∪ (B x).tall) e (fun x => (D x).mark)
  let r := setRead (fun x => older (P x) (B x) (v x) (n x)) e (fun x => (D x).body)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hr : HasScene r (fun u => D u.w) (fun u => J u.w) := h.capture
  have ha : HasTall c (fun u => D u.w) (fun u => u.item) := HasTall.item
  have hb' : HasBody r (fun u => D u.w) (fun u => u.item) := HasBody.item
  have ht := (hp.tall.union hb.tall).filter (fun x d => Here (J x).T d.id (n x) ∧ d.label.v < v x)
    ((hc.here ha.id hn.capture).conj (ha.label.snd.snd.lt hv.capture))
  have hs := (hp.tags.union hb.tags).filter (fun x f => f.birth ≤ n x ∧ n x < f.death ∧ f.label.u < v x)
    ((HasBody.item.birth.leN hn.capture).conj
      ((hn.capture.ltN HasBody.item.death).conj (HasBody.item.label.snd.snd.lt hv.capture)))
  exact ht.pair (hs.filter (fun x f => Here (J x).T f.id (n x)) (hr.here hb'.id hn.capture))

theorem HasScene.info (h : HasScene e D J) (ha : HasView e D a) (hv : Runs e v) :
    HasReading e D (fun x => (a x).info (J x).T (v x)) := by
  let c := setRead (fun x => (a x).floor) e (fun x => (D x).actor)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hf : HasActor c (fun u => D u.w) (fun u => u.item) := HasActor.item
  have ht := ha.tall.filter (fun x d => d.label.v < v x)
    (HasTall.item.label.snd.snd.lt hv.capture)
  have hs := ha.floor.filter (fun x f => Here (J x).T f.tag.id (a x).t ∧ f.tag.label.u < v x)
    ((hc.here hf.tag.id ha.t.capture).conj (hf.tag.label.snd.snd.lt hv.capture))
  exact ht.pair (hs.image (b := fun x => (D x).body) (fun _ => Crossing.tag) HasActor.item.tag)

theorem HasReading.tall (hy : HasReading e D y) :
    HasSet e (fun x => (D x).mark) (fun x => (y x).tall) := hy.fst

theorem HasReading.floor (hy : HasReading e D y) :
    HasSet e (fun x => (D x).body) (fun x => (y x).floor) := hy.snd

theorem HasScene.free (h : HasScene e D J) (hy : HasReading e D y) (hp : HasSweepCell e p) :
    Runs e (fun x => decide ((y x).free (D x).X (J x).side (p x))) := by
  let c := setRead (fun x => (y x).tall) e (fun x => (D x).mark)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have ha : HasTall c (fun u => D u.w) (fun u => u.item) := HasTall.item
  have hd := hp.fst.equal h.side
  apply Runs.conj
  · apply hy.tall.forallMem
    exact hp.right.capture.le (hd.capture.branch ha.label.fst
      ((hc.residual ha.id).sub ha.label.fst))
  apply hd.imp
  apply hy.floor.forallMem
  exact (hp.right.capture.le HasBody.item.label.fst).disj
    (HasBody.item.label.snd.fst.le hp.left.capture)

abbrev HasHigher (e : Ω → R) (D : Ω → Source) (o : ∀ x, Option (Block (D x).Label)) :=
  Runs e (fun x => singletonKey (D x).block (o x))

theorem HasScene.check (h : HasScene e D J) (ho : HasHigher e D o) (hi : HasJob e D i) :
    Runs e (fun x => Scene.check (J x).T (J x).M.query (i x) (o x)) := by
  let l := fun x => (o x).toList
  let c := read l e (fun x => (D x).block)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hz : HasBlock c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : Scan e l (fun x => (D x).block) := ho
  have hw : HasSurvey c (fun u => D u.w) (fun u => u.item.survey) := hz.snd.snd
  have ht := hc.ask hw hz.fst hz.snd.fst hi.capture
  apply (hs.all (fun x b => decide (b.u < (J x).T.last (i x) ∨
    ((J x).M.query ∧ b.survey.ask (J x).T b.l b.u (i x))))
      ((hz.snd.fst.ltN (h.last.apply hi).capture).disj (hc.query.test.conj ht))).congr
  intro x
  dsimp only [l]
  cases o x <;> simp [Scene.check]

theorem HasScene.allow (h : HasScene e D J) (hy : HasReading e D y)
    (ho : HasHigher e D o) (hi : HasJob e D i) :
    Runs e (fun x => ((y x).entry (o x)).allow (J x).T (J x).M.query (i x)) := by
  have hs := hy.floor.image (b := fun x => (D x).key) (fun _ => FloorTag.id) HasBody.item.id
  exact (h.check ho hi).and (hs.mem hi).compl

end SAP.Runtime
