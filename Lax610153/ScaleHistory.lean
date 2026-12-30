/- Adapted for SAP on Lean 4.37.0. See NOTICE. -/
module

public import Lax610153.StripSchedule

@[expose] public section
noncomputable section

/-!
---
title: Strips and charges through all scales
type: definition
---
A history records each common level together with the corresponding
sheet of strips, including the first and last levels. The geometry uses
a neutral policy. The sheets carry the actual mating choices. The
row counts and spine charges use this same list of visits.
-/

namespace Lax610153.ScaleHistory

open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Levels
open Lax610153.StripSchedule Lax610153.Deletions Lax610153.Versions

variable {ι α : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}

/-- The geometry record uses only the two end omissions. The actual
strips use their own finite-block and mate-contraction decisions. -/
def neutralTests : Tests m s (Fin 1) where
  present := fun _ _ _ _ => False
  word := fun _ _ _ _ _ => 0
  moving := fun _ _ _ _ => False
  index := fun _ _ _ _ => 0

def neutralWindows : Windows m s (Fin 1) := fun _ _ _ => neutralTests

def neutralPolicy : Policy S B m s (Fin 1) :=
  fun _ _ _ _ _ _ _ => neutralWindows

/-- The dyadic spine charge pairs the actual thresholds with actual visits
and omits the first, empty system. -/
noncomputable def historySpineCharge (visits : List (Level S B m s × Sheet m s))
    (thresholds : List ℕ) : ℕ :=
  (List.zipWith (fun d p => d * p.1.A.M.ncard) thresholds.tail visits.tail).sum

noncomputable def rowCounts (visits : List (Level S B m s × Sheet m s)) : List ℕ :=
  visits.map fun p => Q p.1.book p.2

/-- One cap controls both prefix complexity and the price per unit
of threshold, allowing the same tiling to be used at the last visit. -/
def sweepLimit (m s r : ℕ) := (r * (m*s*(base s)^m))^3

variable [DecidableEq ι] [LinearOrder α]

/-- A trail with its ordered list of common levels and corresponding
strip sheets. Visits include the first and last level. -/
inductive TrailHistory (g : Rules ι) (policy : Policy S B m s α) :
    Level S B m s → Sheet m s → List ℕ → Level S B m s → Sheet m s → ℕ →
      List (Level S B m s × Sheet m s) → Prop
  | nil {h : Level S B m s} {X : Sheet m s} :
      presents h.book X → TrailHistory g policy h X [] h X 0 [(h,X)]
  | cons {h k t : Level S B m s} {X Y Z : Sheet m s} {d total : ℕ} {ds : List ℕ}
      {visits : List (Level S B m s × Sheet m s)} :
      presents h.book X → Advance g policy h d k → followsLevel h k d X Y →
      TrailHistory g policy k Y ds t Z total visits →
      TrailHistory g policy h X (d :: ds) t Z (k.A.M.ncard + total) ((h,X) :: visits)

end Lax610153.ScaleHistory
