/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedSafe

@[expose] public section

/-! The encoded state of the mixed recurrence has polynomial size. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

namespace MixedCase
variable (P : MixedCase)
def codes := P.N.vertices.map P.key

theorem node_bound (s : P.State) : bits (P.key s) ≤ bits P.codes :=
  bits_mem (List.mem_map_of_mem (P.N.covered s))

theorem edge_bound (b : P.Arc) : bits (P.edge b) ≤ bits P.codes :=
  P.node_bound (b.1.castSucc,b.2)

def rowSize (c d : ℕ) :=
  2*bits P.codes+1 + (2*(P.m*(2*bits P.codes+1))+1 + P.D.ids.length * (2*(3+P.bound c d)+1))

def tableSize (c d : ℕ) :=
  (P.m+1)^2 * P.N.vertices.length^2 * (2*P.rowSize c d+1)

theorem table_bits {c d : ℕ} (rate : FillRate c d) (gs : List ℤ) (hg : gs ⊆ P.ranks) :
    bits ((P.cache gs).map P.saved) ≤ P.tableSize c d := by
  have hl : (P.cache gs).length ≤ (P.m+1)^2 * P.N.vertices.length^2 :=
    Levels.solve_size P.N (gs.map P.L) Quantitative.Cutoff.η hη hu
  refine bits_map (f := P.saved) (b := P.rowSize c d) hl ?_
  intro z hz
  obtain ⟨hl',hb⟩ := P.safe rate gs hg z hz
  have he : bits (z.steps.map P.edge) ≤ P.m * (2*bits P.codes+1) :=
    bits_map (f := P.edge) hl' (fun b _ => P.edge_bound b)
  have hh := P.D.answer_bits z.body (P.bound c d) hb
  have hn := P.node_bound z.enter
  unfold saved rowSize
  rw [bits_pair,bits_pair (z.steps.map P.edge) (P.D.answer z.body)]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) 1) hh)

end MixedCase

end SAP.Runtime
