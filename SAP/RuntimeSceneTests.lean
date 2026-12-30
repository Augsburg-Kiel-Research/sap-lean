/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeScenePorts

@[expose] public section

/-! # The local tests on identifiers, replies and intersections -/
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
variable {i j : ∀ x, (D x).Label} {n : Ω → ℕ}
    {f : ∀ x, Scene.Frame (D x).Label} {d : ∀ x, TallTag (D x).Label}
    {z z' : ∀ x, Crossing (D x).Label}


theorem Runs.asDecision {p q : Ω → Prop} [DecidablePred p] [DecidablePred q]
    (he : ∀ x, p x ↔ q x) (h : Runs e (fun x => decide (q x))) :
    Runs e (fun x => decide (p x)) :=
  h.congr fun x => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,he]

theorem Runs.embEq {I : Ω → Type} [∀ x, DecidableEq (I x)]
    (a : ∀ x, I x ↪ A) {v w : ∀ x, I x}
    (h : Runs e (fun x => a x (v x))) (k : Runs e (fun x => a x (w x))) :
    Runs e (fun x => decide (v x = w x)) :=
  by classical exact (h.equal k).congr fun _ => by simp

theorem Runs.embIf {I : Ω → Type} (a : ∀ x, I x ↪ A) {v w : ∀ x, I x}
    {p : Ω → Prop} [DecidablePred p] (hp : Runs e (fun x => decide (p x)))
    (h : Runs e (fun x => a x (v x))) (k : Runs e (fun x => a x (w x))) :
    Runs e (fun x => a x (if p x then v x else w x)) :=
  (hp.branch h k).congr fun _ => by split <;> rfl

theorem HasScene.here (h : HasScene e D J) (hi : HasJob e D i) (hn : Runs e n) :
    Runs e (fun x => decide (Here (J x).T (i x) (n x))) :=
  ((h.first.apply hi).leN hn).conj (hn.leN (h.last.apply hi))

theorem HasScene.residual (h : HasScene e D J) (hi : HasJob e D i) :
    Runs e (fun x => Scene.r (D x).X (i x)) :=
  h.data.capacity.sub hi.height

theorem HasScene.kappa (h : HasScene e D J) :
    Runs e (fun x => (J x).M.κ) :=
  by
    rcases h.menu with hm | ⟨d,hm⟩
    · exact (Runs.const (1/2^39)).congr fun x => by rw [hm]; rfl
    exact (Runs.const Quantitative.Owner.κ).congr fun x => by rw [hm]; rfl

theorem HasScene.query (h : HasScene e D J) :
    Runs e (fun x => (J x).M.query) :=
  by
    rcases h.menu with hm | ⟨d,hm⟩
    · exact (Runs.const true).congr fun x => by rw [hm]; rfl
    exact (Runs.const false).congr fun x => by rw [hm]; rfl

theorem HasScene.close (h : HasScene e D J) (hi : HasJob e D i) (hj : HasJob e D j) :
    Runs e (fun x => decide (Scene.close (D x).X (J x).M (i x) (j x))) :=
  (((Runs.const 1).sub h.kappa).mul (h.residual hi)).le hj.height

theorem HasJob.reaches (h : HasJob e D i) {v : Ω → Option ℚ}
    (hv : Runs e (fun x => meterKey (v x))) :
    Runs e (fun x => decide (Scene.reaches (D x).X (i x) (v x))) := by
  apply (hv.records.any (fun x q => decide ((1-1/2^146)*q ≤ (D x).X.height (i x)))
    (((Runs.const (1-1/2^146)).mul Runs.slot).le h.height.capture)).congr
  intro x
  cases v x <;> simp [meterKey,singletonKey,Scene.reaches]

theorem HasActor.reply (h : HasActor e D z) :
    Runs e (fun x => replyKey (z x).reply) :=
  h.after.fst.pair h.before.snd

theorem HasActor.joins (h : HasActor e D z) (hf : HasView e D f) :
    Runs e (fun x => decide (Signal.Joins (fun _ =>
      Scene.reaches (D x).X (z x).tag.id (f x).reading) (f x).t (z x).before (z x).after)) := by
  have hp := h.tag.id.reaches hf.reading
  apply Runs.conj
  · apply Runs.embEq (fun _ => tagKey) h.after.fst
    exact Runs.embIf (fun _ => tagKey) hp hf.t.single h.before.fst
  apply Runs.embEq (fun _ => tagKey) h.before.snd
  exact Runs.embIf (fun _ => tagKey) hp hf.t.single h.after.snd

end SAP.Runtime
