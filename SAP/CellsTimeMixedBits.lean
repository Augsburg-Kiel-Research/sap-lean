/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedData

@[expose] public section

/-! A uniform address bound for all paths selected by the two-witness program. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

open Quantitative.Path.Slots
namespace Source
variable (D : Source) {m k : ℕ} {σ E : Type} [DecidableEq σ] [DecidableEq E]
    {c d b : ℕ} {η : ℚ}

theorem witness_bound (h : FillRate c d) (B : Board D.X m k)
    (hb : ∀ t, bits (B.lo t,B.width t) ≤ b)
    (P : SlotGraph D.Label σ E m k 2)
    (bounds : B.Bounds) (hl : 0 < η) (hu : η ≤ 1/32)
    {z : Network.Solution D.Label E k} (hz : z ∈ P.solve B bounds η hl hu) (i : D.Label) :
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

theorem chain_bound (h : FillRate c d) (B : Board D.X m k)
    (hb : ∀ t, bits (B.lo t,B.width t) ≤ b)
    (P : SlotGraph D.Label σ E m k 2)
    {n : ℕ} (keep : E → Bool) (R : Fin n → Chains.Row σ E) (ts : List (Fin m))
    (bounds : B.Bounds) (hl : 0 < η) (hu : η ≤ 1/32)
    {z : Chains.Result D.Label E k n}
    (hz : z ∈ Chains.solve P keep R B ts bounds η hl hu) (i : D.Label) :
    bits (z.addr i) ≤ (D.expanded B.T).boxBound η b c d := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz
  exact D.witness_bound h B hb (Chains.localGraph P keep R B ts) bounds hl hu (z := a) ha i

omit [DecidableEq σ] [DecidableEq E] in
theorem collect_bound (as : List (Entry D.Label σ E))
    (hs : ∀ z ∈ as, ∀ i, bits (z.body.addr i) ≤ b) (hb : bits (0 : ℚ) ≤ b)
    (js : List (Fin as.length)) (i : D.Label) :
    bits ((Levels.collect as js).addr i) ≤ b := by
  induction js with
  | nil => exact hb
  | cons j js ih =>
    rw [Levels.collect]
    simp only [Levels.join,Cells.combine]
    split
    · exact hs _ (List.get_mem as j) i
    · exact ih

end Source

end SAP.Runtime
