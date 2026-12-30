/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionBasis
public import SAP.CellsTimePositionBundles
public import SAP.CellsPositionEntry

@[expose] public section

/-! Every direct reservation starts at one enumerated cell bottom, including reflected reservations. -/
namespace SAP.Runtime
open Cells


open Position
namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)
    {r : ℚ} {a s l u b c d : ℕ} {g : ℤ} {H : Tiny.Layer.Table D.Label} {V : Plan}

theorem positionAddr_bits {z : Layer.Output D.Label r a g}
    (ok : Layer.OK T V l u H z) (hp : ∀ t, bits ((Layer.board T r a g V).lo t,
      (Layer.board T r a g V).width t) ≤ b) (i : D.Label) (hi : bits (z.addr i) ≤ b) :
    bits (Layer.addr V D.X z i) ≤ b := by
  rw [Layer.addr]
  cases he : z.bundle i with
  | none => exact hi
  | some v =>
    obtain ⟨hl,hu,_⟩ := (Layer.choice r a g V D.X i v).mp (ok.exactFit.menu i _ he)
    have small (p) (h : p ∈ palette r a g) : bits (V.lo D.X.capacity p) ≤ b := by
      obtain ⟨t,ht⟩ := Layer.covered r a g _ h
      have hh := hp t
      simp only [bits_pair,Layer.board,ht] at hh
      omega
    dsimp only
    split
    · next h => simpa [Ramp.lo,h] using small _ hu
    · next h => simpa [Ramp.lo,h] using small _ hl

theorem positionEntry_bits (rate : FillRate c d) (hr : 2*r ≤ D.X.capacity) (hg : -(s:ℤ) ≤ g)
    (ht : g < (s:ℤ)+1) (hh : D.Small b H) (ha : bits (D.positionArrivals T) ≤ b)
    (hp : bits (D.positionRange T V r a s) ≤ b)
    (hb : D.boxBound Quantitative.Cutoff.η (bits (D.positionRange T V r a s)) c d ≤ b) :
    D.Small b (fun l u => Layer.entry T r a g V l u H hr) := by
  intro l u i
  simp only [Layer.entry,Cells.combine]
  split
  · exact D.positionWeave_bits T hh ha _ _ _
  have hl : 0 < Quantitative.Cutoff.η := by
    norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n]
  have hu : Quantitative.Cutoff.η ≤ 1/32 := by
    norm_num [Quantitative.Cutoff.η,Quantitative.Cutoff.e,Quantitative.Cutoff.n]
  have panels := D.positionPanel_bits T V r a s hg ht
  apply D.positionAddr_bits T (Layer.valid T r a g V hr l u H)
    (fun t => (panels t).trans hp)
  let N := (D.positionBundles T r a g V l u H).graph.N
  exact (D.network_bits (B := Layer.board T r a g V) rate panels
    N (Layer.geometry T r a g V hr) hl hu i).trans hb

end Source

end SAP.Runtime
