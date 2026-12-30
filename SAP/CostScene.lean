/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeScene
public import SAP.QuantitativeTimeClock
public import SAP.CellsTimeSecond
public import SAP.CellsSweepSide
public import SAP.QuantitativeOwnerComplete

@[expose] public section

/-! The two sweeps share the compressed schedule and the central packing table.
Their finite sets of labels and their queries differ. -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}

open scoped Low

theorem HasInput.sceneSchedule (h : HasInput e D) :
    HasSchedule e D (fun x => Low.clock (D x)) :=
  let t := Low.timing h
  ⟨h,t.times,t.ids,t.first,t.last⟩

theorem HasInput.experiment (h : HasInput e D) (k : ℕ) (side : Bool) (a : ℕ) :
    HasScene e D (fun x => Quantitative.Saturation.experiment (D x).X k (D x).ids
      (D x).nodup (D x).all side a) := by
  have t := h.sceneSchedule
  refine ⟨h,t.times,t.first,t.last,h.radius k,.inl (fun _ => rfl),.const side,.const a,?_⟩
  intro Γ B _ p r hr l v hl hv
  exact (t.seedEntries k).query p hr hl hv

theorem HasInput.ownerScene (h : HasInput e D) (k : ℕ) (d : ℚ) (side : Bool) (a : ℕ) :
    HasScene e D (fun x => Quantitative.Owner.Trial.job (D x).X k (D x).ids
      (D x).nodup (D x).all d side a) := by
  have t := h.sceneSchedule
  refine ⟨h,t.times,t.first,t.last,h.radius k,.inr ⟨d,fun _ => rfl⟩,.const side,.const a,?_⟩
  intro Γ B _ p r hr l v hl hv
  exact (t.seedEntries k).query p hr hl hv

end SAP.Runtime
