/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneBook
public import SAP.CellsTimeNetBits
public import SAP.CellsTimeStack

@[expose] public section

/-! # A uniform address bound independent of the rewards of higher rows -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


open Quantitative.Path.Slots
namespace Source
variable (D : Source) {m k : ℕ} {σ E ν : Type} [DecidableEq σ] [DecidableEq E] [DecidableEq ν]
    {c d b : ℕ} {η : ℚ}

theorem arrival_bound (h : FillRate c d) (B : Board D.X m k)
    (hb : ∀ t, bits (B.lo t,B.width t) ≤ b)
    (P : SlotGraph D.Label σ E m k 0) (A : Arrival D.Label E ν k)
    (bounds : B.Bounds) (hl : 0 < η) (hu : η ≤ 1/32)
    {z : Network.Solution D.Label E k} (hz : z ∈ A.solve P B bounds η hl hu) (i : D.Label) :
    bits (z.addr i) ≤ (D.expanded B.T).boxBound η b c d := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
  unfold Diagram.solve at hx
  split at hx
  · have he := Option.some.inj hx
    subst x
    exact (D.expanded B.T).network_bits (B := SlotGraph.board B) h hb _
      (SlotGraph.bounds B bounds) hl hu (orig i)
  contradiction

theorem pick_bound (h : FillRate c d) (T : Schedule D.X m)
    (C : Scene.Book D.Label (Parcel D.Label) m)
    (hc : 2*C.R < D.X.capacity)
    (hb : ∀ t, let B := Palette.board T C.R C.a C.g
      bits (B.lo t,B.width t) ≤ b)
    {y : Scene.Book.Pick C} (hy : y ∈ C.select T hc) (i : D.Label) :
    bits (y.placed.addr i) ≤ (D.expanded T).boxBound accuracy b c d := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact D.arrival_bound h (Palette.board T C.R C.a C.g) hb
    (Chains.localGraph (C.program T) C.keep C.row (Palette.board T C.R C.a C.g) C.ts)
    ((C.arrival T).observes C.row)
    (Palette.geometry T C.R C.a C.g hc.le)
    (by norm_num [accuracy]) (by norm_num [accuracy]) (z := x) hx i

end Source
end SAP.Runtime
