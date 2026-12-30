/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRowSearch

@[expose] public section

/-!
# Optimizing the rows subject to a fixed family of small rectangles

The grid sweep can recompute both rows while preserving all rectangles of
a supplied rational packing, even if the free intervals change over time.
-/
namespace SAP.Quantitative.Rows.Search
open Finset

variable {ι : Type} [LinearOrder ι] (X : Instance ι) (a : Answer ι)

def Free (i : ι) (b : ℚ) : Prop :=
  i ∉ a.tasks ∧ ∀ j ∈ a.tasks, X.Meet i j →
    b + X.height i ≤ a.addr j ∨ a.addr j + X.height j ≤ b

instance (i : ι) (b : ℚ) : Decidable (Free X a i b) := by unfold Free; infer_instance

def free (i : ι) (b : ℚ) := decide (Free X a i b)

def Compatible (rows : Answer ι) : Prop :=
  Disjoint rows.tasks a.tasks ∧
  ∀ i ∈ rows.tasks, ∀ j ∈ a.tasks, X.Meet i j →
    (rows.addr i:ℝ) + X.height i ≤ a.addr j ∨ (a.addr j:ℝ) + X.height j ≤ rows.addr i

theorem compatible_iff (rows : Answer ι) :
    Compatible X a rows ↔ ∀ i ∈ rows.tasks, free X a i (rows.addr i) = true := by
  constructor
  · intro h i hi
    apply decide_eq_true
    exact ⟨disjoint_left.mp h.1 hi,fun j hj hm => by exact_mod_cast h.2 i hi j hj hm⟩
  · intro h
    have hh (i : ι) (hi : i ∈ rows.tasks) := of_decide_eq_true (h i hi)
    exact ⟨disjoint_left.mpr fun i hi => (hh i hi).1,
      fun i hi j hj hm => by exact_mod_cast (hh i hi).2 j hj hm⟩

theorem placement (ids : List ι) :
    Flush X (optimize X (free X a) ids) ∧ Compatible X a (optimize X (free X a) ids) := by
  obtain ⟨h,h'⟩ := legal X (free X a) ids
  exact ⟨h,(compatible_iff _ _ _).mpr (fun i hi => (h' i hi).2)⟩

theorem best (ids : List ι) (hn : ids.Nodup) {rows : Answer ι}
    (hr : Flush X rows) (hc : Compatible X a rows) (hi : ∀ i ∈ rows.tasks, i ∈ ids) :
    X.value rows.tasks ≤ X.value (optimize X (free X a) ids).tasks :=
  maximal X (free X a) ids hn hr (fun i hm => ⟨hi i hm,(compatible_iff _ _ _).mp hc i hm⟩)

section

def augment (ids : List ι) := join (optimize X (free X a) ids) a

theorem augment_spec (ids : List ι) (ha : X.Valid a) :
    X.Valid (augment X a ids) ∧
    X.value (augment X a ids).tasks = X.value (optimize X (free X a) ids).tasks + X.value a.tasks := by
  obtain ⟨hr,hd,hs⟩ := placement X a ids
  exact merge hr.valid
    ⟨ha,fun i hi => hr.window ha i hi (fun j hj hm => hs j hj i hi (X.meet_symm hm))⟩ hd

theorem augment_max (ids : List ι) (hn : ids.Nodup) (ha : X.Valid a) {rows : Answer ι}
    (hr : Flush X rows) (hc : Compatible X a rows) (hi : ∀ i ∈ rows.tasks, i ∈ ids) :
    X.value rows.tasks + X.value a.tasks ≤ X.value (augment X a ids).tasks := by
  rw [(augment_spec X a ids ha).2]
  exact add_le_add_left (best X a ids hn hr hc hi) _

end

end SAP.Quantitative.Rows.Search
