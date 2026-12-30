/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedBase
public import SAP.CellsTimeMixedBits

@[expose] public section

/-! A single bound controls every address in every table, regardless of preceding choices. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

open Quantitative.Cutoff (η)
namespace MixedCase
variable (P : MixedCase)
def ranks := (P.F.indices P.a).sort (· ≤ ·)
def panels := P.ranks.map (P.D.panels P.T P.r P.a)
def cache (gs : List ℤ) := Levels.solve P.N η hη hu (gs.map P.L)

def bound (c d : ℕ) :=
  bits (0 : ℚ) + (P.D.expanded P.T).boxBound η (bits P.panels) c d

theorem panel_bits {g : ℤ} (hg : g ∈ P.ranks) (t : Fin (P.L g).k) :
    bits ((P.L g).lo t,(P.L g).width t) ≤ bits P.panels := by
  apply le_trans _ (bits_mem (List.mem_map_of_mem hg (f := P.D.panels P.T P.r P.a)))
  exact bits_mem (List.mem_map_of_mem (List.mem_finRange t))

theorem safe {c d : ℕ} (rate : FillRate c d) (gs : List ℤ) (hg : gs ⊆ P.ranks) :
    ∀ z ∈ P.cache gs, z.steps.length ≤ P.m ∧ ∀ i, bits (z.body.addr i) ≤ P.bound c d := by
  induction gs with
  | nil => simp [cache,Levels.solve]
  | cons g gs ih =>
    let rs := P.cache gs
    let L := P.L g
    have hh := ih (fun _ h => hg (List.mem_cons_of_mem _ h))
    intro z hz
    change z ∈ P.fill g rs at hz
    obtain ⟨⟨ts,s,t⟩,hm,hc⟩ := List.mem_filterMap.mp hz
    have hl := ((Levels.mem_jobs P.N ts s t).mp hm).sublist
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hc
    have ok := (Chains.solve_spec (L.program P.N s t) L.keep (rows P.D.X rs) L.board ts
      hl L.good η hη hu).1 a ha
    constructor
    · change a.route.length ≤ P.m
      rw [← List.length_map (f := (L.program P.N s t).time),ok.time]
      exact hl.length_le.trans_eq List.length_finRange
    intro i
    simp only [Levels.assemble,Levels.join,Cells.combine]
    split
    · exact P.D.collect_bound rs (fun u h => (hh u h).2) (Nat.le_add_right _ _) _ _
    · exact (P.D.chain_bound rate L.board (P.panel_bits (hg List.mem_cons_self))
        (L.program P.N s t) L.keep (rows P.D.X rs) ts L.good hη hu (z := a) ha i).trans
          (Nat.le_add_left _ _)

end MixedCase

end SAP.Runtime
