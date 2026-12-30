/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeConfig
public import SAP.RuntimeAllowed

@[expose] public section

/-! # Specializing the graph interface to the joint sweep board -/
namespace SAP.Runtime
open Cells


abbrev Sheet.arena (P : Sheet) : Arena (List ℕ) ArcCode :=
  ⟨P.D,P.B.Vertex,P.B.Arc,P.k,P.vertex,P.arc,P.B.graph⟩

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {P : Ω → Sheet}

theorem HasSlots.arena (h : HasSlots e P) :
    HasArena e (fun x => (P x).arena) := by
  refine ⟨h.gate.data,h.toHasSheet.initial,h.toHasSheet.vertices,?_,?_⟩
  · intro Γ T _ p r k i s hi hs
    exact (h.toHasSheet.rebase p k).edges (v := s) hi hs
  · intro Γ T _ p r k a ha
    have hu := h.rebase p k
    have he : HasArc r (fun x => P (p x)) a := ha
    exact ⟨he.dst,hu.toHasSheet.fee he,hu.limits he,hu.permissions he⟩

theorem HasSlots.config (h : HasSlots e P) (K : ℕ) (hk : ∀ x, (P x).k = K)
    (bounds : ∀ x, (P x).B.Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasConfig e (fun x => (P x).D) (fun x => (P x).B.config (bounds x) η hp hu) := by
  refine ⟨h.gate.data,h.times,⟨K,hk⟩,⟨η,hp,hu,fun _ => rfl⟩,.const 0,?_,
    h.ids,h.first,h.last,h.width,?_⟩
  · exact (((Runs.const 2).plus h.gate.data.card).plus h.times).plus h.cols
  · intro Γ T _ p r k i c hi hc
    exact Runs.const true

end SAP.Runtime
