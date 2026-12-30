/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeCorners
public import SAP.QuantitativeRegions

@[expose] public section

/-!
# Quadratic table of profile regions

Two optional pivots index each region. At most one rule per available
task is needed, and every feasible subset admits the resulting
dissection. The generic table therefore optimizes exactly.
-/
namespace SAP.Quantitative.Rows.Profile.Corners
open Finset Dissection
variable {ι : Type} [LinearOrder ι] (X : Instance ι) (rows : Answer ι)

def separator : Separator ι where
  before := Before X rows
  after := After X rows
  ok := OK X rows
  priority := slackLeft X rows
  beforeDec := inferInstance
  afterDec := inferInstance
  symm := symm
  beforeTrans := Before.trans
  afterTrans := After.trans
  beforeClear := Before.clear
  afterClear := After.clear
  apart := apart
  partition := partition

def choose := (separator X rows).choose X.profit

theorem choose_spec (s : Finset ι) :
    choose X rows s ⊆ s ∧ Legal (OK X rows) (choose X rows s) ∧
    ∀ u ⊆ s, Legal (OK X rows) u → X.value u ≤ X.value (choose X rows s) := by
  exact (separator X rows).choose_spec X.profit s

end SAP.Quantitative.Rows.Profile.Corners
