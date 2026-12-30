/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceBooks
public import SAP.CellsTimeEntryBits

@[expose] public section

/-! Every address is copied from a higher table, a split choice, a cell endpoint or a DSA execution. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m) (V : Plan) (r : ℚ)
    (t : ℕ) {ks : List ℤ} {k : ℤ} {c d b : ℕ} {H : Tiny.Layer.Table D.Label}

theorem price_step_bits (rate : FillRate c d) (hk : k ∈ ks)
    (ok : 2*(4*K*V.scale k) ≤ D.X.capacity) (hh : D.Small b H)
    (ha : bits (D.positionArrivals T) ≤ b)
    (he : bits (D.priceBook V t ks) ≤ b)
    (hb : D.boxBound Cutoff.η (bits (D.priceBook V t ks)) c d ≤ b) :
    D.Small b (Layer.step T r (V.scale k) t (V.positive k) ok H) := by
  intro l u i
  simp only [Layer.step,Layer.entry,Cells.combine]
  split
  · exact D.positionWeave_bits T hh ha _ _ _
  let M := Layer.program T r (V.scale k) t l u H
  let N := (Layer.bundles (V.scale k) t D.X).network T M.network M.idle
  let z := Layer.solve T r (V.scale k) t (V.positive k) ok l u H
  change bits (Layer.addr (V.scale k) D.X z i) ≤ b
  rw [Layer.addr]
  cases z.bundle i with
  | none =>
    have hl : 0 < Cutoff.η := by norm_num [Cutoff.η,Cutoff.e,Cutoff.n]
    have hu : Cutoff.η ≤ 1/32 := by norm_num [Cutoff.η,Cutoff.e,Cutoff.n]
    exact (D.network_bits (B := Layer.board T (V.scale k) t) rate (D.price_bits V t ks hk)
      N (Layer.geometry T t (V.positive k) ok) hl hu i).trans hb
  | some v =>
    obtain ⟨a,j,q⟩ := v
    cases a
    · exact (D.price_addr_bits V t ks hk (false,j)).trans he
    · exact (D.price_addr_bits V t ks hk (true,q)).trans he

end Source
end SAP.Runtime
