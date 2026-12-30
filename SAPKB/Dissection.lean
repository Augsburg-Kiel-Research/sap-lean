/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.BasicApprox
public import SAPKB.Ranked
public import Lax610153Proofs.FastIsolation
public import Lax610153Proofs.SlabChain
public import Lax610153Proofs.GroupTerminalAxes

@[expose] public section

/-! Instantiate the geometric dissection theorem once, before any input
is given. No dissection or packing is supplied to the algorithm. -/
namespace SAP.Quantitative.Cutoff
open Contact Contact.Drawing Lax610153Proofs

def cutWidth := Lax610153.FastLift.width (4*n)
def limitsFor (W depth : ℕ) : Limits :=
  ⟨depth,(W+2)^4,((W+1)+1)*(W+2)^8,W+1⟩

abbrev limits := limitsFor cutWidth

theorem uniform_dissection :
    Dissections ((cutWidth+2)^4) ((cutWidth+2)^8) (cutWidth+1) (e/4) := by
  have reg : KB.Regular :=
    ⟨fun h => region_isClosed h,fun h => region_closure_interior h,fun h => region_frontier_axes h⟩
  rw [show e/4 = 1 / (((4*n : ℕ) : ℚ)) by norm_num [e,n]]
  exact KB.ranked reg (faster_dissection_grid (4*n) (by norm_num [n]))

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι)
    (ids : List ι) (tag : ι ↪ Fin (Fintype.card ι))

theorem cuts_for (k depth W : ℕ)
    (dis : Dissections ((W+2)^4) ((W+2)^8) (W+1) (e/4)) :
    Cuts X k ids (limitsFor W depth) tag := by
  have hc : Clocks (places X k ids (limitsFor W depth)) := fun _ h => starts h
  exact partitionable (tag := tag) (cap := widthBound k (limitsFor W depth)) hc dis

theorem uniform_cuts (k depth : ℕ) : Cuts X k ids (limits depth) tag :=
  cuts_for X ids tag k depth cutWidth uniform_dissection

theorem geometry_of_trim (depth : ℕ)
    (tr : ∀ k ∈ Finset.range trials, ∀ s y, X.Fits s y →
      Retained X k s → Trimmed X k (limits depth) s y) :
    Geometry X ids (limits depth) tag :=
  ⟨fun k _ => uniform_cuts X ids tag k depth,tr⟩

end SAP.Quantitative.Cutoff
