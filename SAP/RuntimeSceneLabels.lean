/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneTable
public import SAP.CellsSweepFinal
public import SAP.QuantitativeTimeProducts

@[expose] public section

/-! # Recovering task labels and reflected addresses from the selected rows -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {F : ∀ x, Scene.Parcel (D x).Label} {i : ∀ x, (D x).Label}

theorem HasScene.assignedNames (h : HasScene e D J) (hf : HasParcel e D m F) :
    Low.Jobs e D (fun x => Scene.assignedNames (m x) (F x)) := by
  let c := setRead (fun x => Finset.range (m x)) e (fun _ => Function.Embedding.refl ℕ)
  have hc : HasParcel c (fun u => D u.w) (fun u => m u.w) (fun u => F u.w) := hf.capture
  have ht : Runs c (fun u => u.item) := HasSet.item
  apply h.times.upto.biUnion
  exact (hc.trace.pick ht (fun u => Finset.mem_range.mp ((mem_ordered _ _ _).mp u.mem))).names

theorem HasScene.storedBase (h : HasScene e D J) (hf : HasParcel e D m F)
    (hi : HasJob e D i) :
    Runs e (fun x => Scene.storedBase (J x) (F x) (i x)) := by
  have hv := hf.trace.pick (h.first.apply hi)
    (fun x => ((J x).T.length _).trans_lt ((J x).T.ends _))
  have hu := hv.tall.existsMem (fun x a => a.id = i x) (HasTall.item.id.eq hi.capture)
  have hy := hv.tall.sum (fun _ a => a.label.main) HasTall.item.label.fst
  have hs := hv.floor.filter (fun x z => z.tag.id = i x) (HasActor.item.tag.id.eq hi.capture)
  have hz := hs.sum (fun _ z => z.tag.label.bottom) HasActor.item.tag.label.fst
  exact (hv.tall.nonempty.conj hu).branch hy hz

theorem HasScene.readLabels (h : HasScene e D J) (hf : HasParcel e D m F) :
    HasAnswer e D (fun x => Scene.readLabels (J x) (F x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hs : HasParcel c (fun u => D u.w) (fun u => m u.w) (fun u => F u.w) := hf.capture
  have ht := hc.storedBase hs hi
  unfold HasAnswer Source.answer
  apply h.data.tab
  exact ((hc.assignedNames hs).mem hi).pair
    (hc.side.test.branch ((hc.residual hi).sub ht) ht)

theorem HasScene.result (h : HasScene e D J) (hf : HasParcel e D m F) :
    HasAnswer e D (fun x => Scene.result (J x) (F x)) :=
  (h.readLabels hf).combine hf.output h.data

end SAP.Runtime
