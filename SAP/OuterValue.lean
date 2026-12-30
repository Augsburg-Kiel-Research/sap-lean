/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterSides

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

open Quantitative.Cutoff (shortNames)
open Quantitative.Saturation (prelim)
open Position (Sides extraNames)
open scoped Classical
variable {D : ι → Bool} {a : Bool} {r : Finset ι}

def benchmark (P : Classes ι) (l u : Finset ι) :=
  P.X.value (large P) + P.X.value l + P.X.value u

theorem Pick.value (h : Pick P y D a far col r) (g : Geometry P y) :
    benchmark P (lo P y D a ∪ r) (up P y D a) =
      P.rowC - P.X.value (shortNames P) - P.X.value (extraNames P y D a) + P.X.value r := by
  have dis : Disjoint (lo P y D a) r := disjoint_left.mpr fun _ hl hr =>
    not_joint (h.small hr) (kept_spec (mem_filter.mp hl).1).1
  have split : P.X.value (lo P y D a) + P.X.value (up P y D a) = P.X.value (kept P y D a) :=
    sum_filter_add_sum_filter_not _ _ _
  have sub : shortNames P ∪ extraNames P y D a ⊆ P.J :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have he : P.X.value (kept P y D a) + P.X.value (shortNames P ∪ extraNames P y D a) =
      P.X.value P.J := sum_sdiff sub
  have big := (large_spec g.large).2.2
  have du : Disjoint (shortNames P) (extraNames P y D a) := disjoint_left.mpr fun _ hl hu =>
    (mem_filter.mp hl).2.not_ge (mem_filter.mp hu).2.1
  have hu : P.X.value (shortNames P ∪ extraNames P y D a) =
      P.X.value (shortNames P) + P.X.value (extraNames P y D a) := sum_union du
  have hl : P.X.value (lo P y D a ∪ r) = P.X.value (lo P y D a) + P.X.value r := sum_union dis
  unfold benchmark Classes.rowC
  linarith only [split,he,big,hu,hl]

theorem Pick.bound (h : Pick P y D a far col r) (g : Geometry P y) :
    benchmark P (lo P y D a ∪ r) (up P y D a) ≤ P.X.value P.s := by
  rw [h.value g,Classes.rowC]
  have sub : r ⊆ P.S := fun _ hi => h.small hi
  linarith only [P.parts,P.X.value_mono sub,P.X.value_nonneg P.I,
    P.X.value_nonneg (shortNames P),P.X.value_nonneg (extraNames P y D a)]

end SAP.Outer
