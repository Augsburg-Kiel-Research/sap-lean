/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeLarge
public import SAP.CellsJointOutput

@[expose] public section

/-! Tagging a job for DSA uses its position in the input list. Looking up an address by that position works for arbitrary cell order. -/
namespace SAP.Runtime
open Cells


namespace Source
variable (D : Source)

def boxTag (i : D.Label) := DSA.Machine.Boxing.item D.X.toInstance D.index i

def boxData (a w : ℚ) (l : List D.Label) : Cells.Record := ((a,w),l.map D.boxTag)

def coordinates (y : D.Label → ℚ) (l : List D.Label) :=
  l.map fun i => (D.index i,y i)

theorem index_read (l : List D.Label) (i : D.Label) (y : D.Label → ℚ) :
    (D.coordinates y l).lookup (D.index i) = if i ∈ l then some (y i) else none := by
  induction l with
  | nil => simp [coordinates]
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simp [coordinates]
    simp [coordinates] at ih
    have he : (D.index i == D.index j) = false := by simp [h]
    simp [coordinates,List.lookup_cons,h,ih,he]

theorem coordinates_all {κ : Type} (cs : List κ) (zs : κ → List D.Label) (y : D.Label → ℚ) :
    (cs.map fun c => D.coordinates y (zs c)).flatten =
      D.coordinates y (cs.map zs).flatten := by
  simp [coordinates,List.map_flatten,List.map_map,Function.comp_def]

end Source

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {i : ∀ x, (D x).Label} {l : ∀ x, List (D x).Label}
    {a w : Ω → ℚ}

theorem HasJob.boxTag (hi : HasJob e D i) : Runs e (fun x => (D x).boxTag (i x)) :=
  (hi.start.pair (hi.stop.pair hi.height)).pair hi.index

theorem HasJobs.boxData (h : HasJobs e D l) (ha : Runs e a) (hw : Runs e w) :
    Runs e (fun x => (D x).boxData (a x) (w x) (l x)) := by
  refine (ha.pair hw).pair ?_
  apply Scan.map h (fun x => (D x).boxTag)
  exact HasJobs.item.boxTag

end SAP.Runtime
