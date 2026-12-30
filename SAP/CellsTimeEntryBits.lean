/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBasis
public import SAP.CellsTimeNetBits
public import SAP.CellsTimeCacheBits

@[expose] public section

/-! Each output address is copied from a higher entry, a mark split or one DSA run. -/
namespace SAP.Runtime
open Cells


open Tiny

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)
    {r : ℚ} {a s l u b c d : ℕ} {g : ℤ} {H : Layer.Table D.Label}

theorem weave_bits (hh : D.Small b H) (ha : bits (D.arrivals T) ≤ b)
    (v : Option (Layer.Mark D.Label)) (js : List (Layer.Mark D.Label)) (i : D.Label) :
    bits ((Layer.weave T l u H v js).addr i) ≤ b := by
  induction js generalizing v with
  | nil => exact hh _ _ _
  | cons j js ih =>
    rw [Layer.weave]
    simp only [Layer.join,Cells.combine]
    split
    · exact hh _ _ _
    split
    · exact (D.arrival_bits T j).trans ha
    exact ih _

theorem entry_bits (rate : FillRate c d) (hr : 2*r ≤ D.X.capacity) (hg : -(s:ℤ) ≤ g)
    (ht : g < (s:ℤ)+1) (hh : D.Small b H) (ha : bits (D.arrivals T) ≤ b)
    (hb : D.boxBound Quantitative.Cutoff.η (bits (D.panelRange T r a s)) c d ≤ b) :
    D.Small b (fun l u => Layer.entry T r a g l u H hr) := by
  intro l u i
  simp only [Layer.entry,Cells.combine]
  split
  · exact D.weave_bits T hh ha _ _ _
  have hl : 0 < Quantitative.Cutoff.η := by
    norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n]
  have hu : Quantitative.Cutoff.η ≤ 1/32 := by
    norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n]
  exact (D.network_bits (B := Layer.board T r a g) rate (D.panel_bits T r a s hg ht)
    (Layer.program T r a g l u H).network (Layer.geometry T r a g hr) hl hu i).trans hb

theorem cache_preserves {b : ℕ} (hh : D.Small b H) (hz : bits (0 : ℚ) ≤ b) (m : ℕ) :
    D.Small b (Layer.cache m H) := by
  intro l u i
  rw [cached_at]
  split
  · exact hh _ _ _
  · exact hz

end Source

end SAP.Runtime
