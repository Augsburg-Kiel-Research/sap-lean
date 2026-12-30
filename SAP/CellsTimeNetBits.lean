/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBoxBits

@[expose] public section

/-! Bounds for all outputs of a network, uniform over the rewards of the chosen edges. -/
namespace SAP.Runtime
open Cells


open Fixed.Config

namespace Source
variable (D : Source)
    {m k : ℕ} {B : Board D.X m k} {η : ℚ} {b c d : ℕ}
    {σ E : Type} [DecidableEq σ] [DecidableEq E]

theorem network_bits (h : FillRate c d) (hb : ∀ t, bits (B.lo t,B.width t) ≤ b)
    (N : Network D.Label σ E k) (bounds : B.Bounds) (hl : 0 < η) (hu : η ≤ 1/32)
    (i : D.Label) :
    bits ((N.solve B bounds η hl hu).addr i) ≤ D.boxBound η b c d := by
  let base := B.config bounds η hl hu
  have hf : bits ((N.fallback B).addr i) ≤ D.boxBound η b c d := Nat.le_add_right _ _
  unfold Network.solve
  cases he : (N.trials B bounds η hl hu).argmax (N.score D.X) with
  | none => exact hf
  | some z =>
    have hz : z ∈ (N.trials B bounds η hl hu).argmax (N.score D.X) := he
    rcases List.mem_cons.mp (List.argmax_mem hz) with rfl|hs
    · exact hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    let C := base.guess j
    let w := (Graph.play C (N.graph B.T)).1
    change bits ((N.candidate B C).addr i) ≤ _
    by_cases hw : N.good B C w
    · rw [Network.candidate,ite_eq_left hw]
      exact D.cell_bits (B := B) h hb hl hu (B.prepared bounds rfl hw.1) i
    · rw [Network.candidate,ite_eq_right hw]
      exact hf

end Source

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source} {b : Ω → ℕ}

theorem HasInput.tagBound (h : HasInput e D) :
    Runs e (fun x => (D x).tagBound) := by
  have ht := Scan.map h.ids (fun x => (D x).boxTag) HasJobs.item.boxTag
  exact h.num.times (((Runs.const 2).times ht.length).plus (.const 1))

theorem HasInput.boxBound (h : HasInput e D) (η : ℚ) (hb : Runs e b) (c d : ℕ) :
    Runs e (fun x => (D x).boxBound η (b x) c d) := by
  have recs := (((Runs.const 2).times hb).plus (.const 1)).plus h.tagBound
  have inn := ((Runs.const (2*bits η+1)).plus recs).plus (.const 1)
  exact (Runs.const (bits (0 : ℚ))).plus ((Runs.const c).times (inn.powN d))

end SAP.Runtime
