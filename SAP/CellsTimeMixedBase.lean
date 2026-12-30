/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedData

@[expose] public section

/-! The choices and rows returned by the concrete time interval program. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

open Quantitative.Cutoff (η)

namespace MixedCase
variable (P : MixedCase)
theorem hη : 0 < η := by norm_num [η,Quantitative.Cutoff.e,Quantitative.Cutoff.n]
theorem hu : η ≤ 1/32 := by norm_num [η,Quantitative.Cutoff.e,Quantitative.Cutoff.n]
abbrev pick (g : ℤ) (rs : List P.Row) (ts : List (Fin P.m)) (s t : P.State) :=
  Chains.solve ((P.L g).program P.N s t) (P.L g).keep (rows P.D.X rs)
    (P.L g).board ts (P.L g).good η hη hu

abbrev call (g : ℤ) (rs : List P.Row) (ts : List (Fin P.m)) (s t : P.State) :=
  Levels.call P.N (P.L g) rs η hη hu ts s t

abbrev fill (g : ℤ) (rs : List P.Row) :=
  Levels.fill P.N (P.L g) rs η hη hu

end MixedCase


end SAP.Runtime
