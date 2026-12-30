/- Adapted for SAP on Lean 4.37.0. See NOTICE. -/
module

public import Lax610153.SegmentTrees

@[expose] public section
noncomputable section

/-!
---
title: The active regions of a partial dissection
type: definition
---
The current leaves carry a set of marks and a bound on inherited
reflex corners. The active regions have interior witnesses, and every
surviving segment lies strictly inside a current leaf.
-/

namespace Lax610153.PartialDissection

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.SegmentTrees
open scoped Classical

/-- A reflex corner has exactly one missing local quadrant. -/
def reflexAt (P : Region) (p : Point) : Prop :=
  ∃ r u : Bool, ¬ quadrant P p r u ∧
    ∀ r' u', (r', u') ≠ (r, u) → quadrant P p r' u'

variable {ι : Type}

structure GroupState (B : Box ℝ) (S : ι → Segment) (V : Finset ι) (G : ℕ)
    (F : Finset Region) (a : ℕ) (H : Set Region) (old M : Finset Point) : Prop where
  tree : RegionTree (10^100*G^8) (boxSet B) H
  finite : H.Finite
  located : ∀ i ∈ V, ∃ P ∈ H, points (S i) ⊆ interior P
  mark : ∀ Q ∈ F, ∃ x ∈ M, x ∈ interior Q
  small : old.card ≤ a
  within : ∀ x ∈ old, x ∈ interior (boxSet B)
  leaves : ∀ P ∈ H, IsRegion P ∧ sides P ≤ 512*G^2 ∧
    {p | reflexAt P p}.ncard ≤ 2*G ∧
    (M.filter (· ∈ interior P)).card ≤ G ∧
    (∀ p ∈ interior (boxSet B), reflexAt P p → p ∈ old)

def CurrentGroups (B : Box ℝ) (S : ι → Segment) (V : Finset ι) (G : ℕ)
    (F : Finset Region) (a : ℕ) := ∃ H old M, GroupState B S V G F a H old M

end Lax610153.PartialDissection
