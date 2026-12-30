/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostScene
public import SAP.RuntimeSceneProgram

@[expose] public section

/-! Running every shift of the saturation and owner sweeps. -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}

open scoped Low
open Quantitative.Cutoff

theorem HasInput.sweepOutputs (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Quantitative.Saturation.sweepOutputs
      (D x).X k (D x).ids (D x).nodup (D x).all) := by
  let f := fun x (z : Bool × ℕ) => (D x).answer (Quantitative.Saturation.experiment
    (D x).X k (D x).ids (D x).nodup (D x).all z.1 z.2).run
  apply (Runs.mapConst ([false,true] ×ˢ List.range n) (f := f)
    (fun z _ => HasScene.run (h.experiment k z.1 z.2) h.sceneSchedule.ids)).congr
  intro x
  simp only [Quantitative.Saturation.sweepOutputs,List.map_map,Function.comp_def,f]

theorem HasInput.ownerOutputs (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Quantitative.Cutoff.ownerOutputs
      (D x).X k (D x).ids (D x).nodup (D x).all) := by
  let f := fun x d z a => (D x).answer (Quantitative.Owner.Trial.job
    (D x).X k (D x).ids (D x).nodup (D x).all d z a).run
  let g := fun x d z => (List.range n).map (f x d z)
  have hg (d : ℚ) (z : Bool) : Runs e (fun x => g x d z) :=
    Runs.mapConst _ (fun a _ => HasScene.run (h.ownerScene k d z a) h.sceneSchedule.ids)
  apply (Runs.flatMapConst ([49/100,8/100] : List ℚ)
    (f := fun x d => [false,true].flatMap (g x d))
    (fun d _ => Runs.flatMapConst _ (fun z _ => hg d z))).congr
  intro x
  simp only [Quantitative.Cutoff.ownerOutputs,List.map_flatMap,List.map_map,Function.comp_def,g,f]

end SAP.Runtime
