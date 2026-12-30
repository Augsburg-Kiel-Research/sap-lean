/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneSteps

@[expose] public section

/-! # Filtering the catalogue and producing all transitions for a rank -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {E : ∀ x, List (Scene.Step (D x).Label (m x))}
    {b : ∀ x, Scene.Step (D x).Label (m x)}
    {t : ∀ x, Scene.Record (D x).Label}
    {rs : ∀ x, List (Scene.Record (D x).Label)}
    {r : ∀ x, Scene.Region (D x).Label}
    {f : ∀ x, Scene.Frame (D x).Label}
    {F : ∀ x, Scene.Parcel (D x).Label}
    {g : Ω → ℤ} {v w : Ω → ℚ} {flag : Ω → Bool}


theorem HasSweepRow.key (h : HasSweepRow e D m t) :
    HasArea e D (fun x => (t x).key) := h.fst

theorem HasSweepRow.saved (h : HasSweepRow e D m t) :
    HasParcel e D m (fun x => (t x).saved) := h.snd.snd

theorem HasSweepRows.item :
    HasSweepRow (read rs e (fun x => (D x).saved (m x))) (fun u => D u.w)
      (fun u => m u.w) (fun u => u.item) := Runs.item _ _ _

theorem HasArea.reduce (hr : HasArea e D r) (hv : Runs e v) :
    HasArea e D (fun x => (r x).reduce (D x).X (v x)) :=
  hr.fst.pair ((hr.P.visible hv).pair (hr.B.visible hv))

theorem HasScene.optionsFor (h : HasScene e D J) (hv : Runs e v) (hw : Runs e w) (hg : Runs e g)
    (hs : HasSweepRows e D m rs) (hr : HasArea e D r) (hl : ∀ x, (r x).l < (r x).v)
    (hu : ∀ x, (r x).v ≤ m x) :
    HasSweepSteps e D m (fun x => Scene.optionsFor (J x) (v x) (w x) (g x) (rs x) (r x)) := by
  apply Scan.append
  · have hp := h.gapPass hr hv hw hl hu
    apply (hp.branch (h.gapStep hg hr).single (.const [])).congr
    intro x
    dsimp only
    split <;> rfl
  let c := read rs e (fun x => (D x).saved (m x))
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have ht : HasSweepRow c (fun u => D u.w) (fun u => m u.w) (fun u => u.item) := HasSweepRows.item
  have hq := hr.reduce (h.shift.cutoff (hg.addZ (.const 1)))
  have he := Runs.embEq (e := c) (fun u => (D u.w).region) ht.key hq.capture
  have hp := hc.passes hr.capture hv.capture hg.capture ht.saved (fun u => hl u.w) (fun u => hu u.w)
  have hy := Scan.filter hs (fun x t => decide
    (t.key = (r x).reduce (D x).X (Scene.cutoff (J x).a (g x+1)) ∧
     Scene.passes (J x) (v x) (g x) (r x).l (r x).v (r x).P (r x).B t.saved)) (he.conj hp)
  apply hy.mapTo
  exact h.capture.liftStep hg.capture hr.capture HasSweepRows.item.saved

theorem HasScene.tiles (h : HasScene e D J) (hv : Runs e v) (hw : Runs e w) (hg : Runs e g)
    (hs : HasSweepRows e D m rs) :
    HasSweepSteps e D m (fun x => Scene.tiles (J x) (v x) (w x) (g x) (rs x)) := by
  apply Scan.append
  · let c := read (fun x => (J x).frameList maxActors) e (fun x => (D x).view)
    have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
    have hf : HasView c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
    have ht := (h.frameList maxActors).filter (fun x f => decide (Scene.ready (J x)
      (v x) (w x) (g x) f)) (hc.ready hf hv.capture hw.capture hg.capture)
    apply ((Runs.const [false,true]).records.product ht).mapTo
    exact h.capture.singleStep hg.capture (Runs.item _ _ _).fst (Runs.item _ _ _).snd
  let c := read (fun x => (J x).regions (v x)) e (fun x => (D x).region)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hr : HasArea c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  apply (h.regions hv).bind
  exact hc.optionsFor hv.capture hw.capture hg.capture hs.capture hr
    (fun u => (Scene.Job.region_iff.mp u.mem).1)
    (fun u => (Scene.Job.region_iff.mp u.mem).2.1)

end SAP.Runtime
