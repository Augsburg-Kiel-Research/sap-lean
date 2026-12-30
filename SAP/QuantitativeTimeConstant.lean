/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeGroups

@[expose] public section

/-! Packing all eligible groups and summing their disjoint contributions in the tile search. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
attribute [local instance 2100] Finset.decidableDforallFinset
variable {a : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label} {z : Ω → ℚ × ℚ}

theorem Timing.gather (h : Timing e D T) (hs : Jobs e D s) (ha : HasAnswer e D a) :
    HasAnswer e D (fun x => Rows.Runs.gather (T x) (a x) (s x)) := by
  let l := fun x => (Rows.Runs.eligible (D x).X (a x) (s x)).image (Rows.Runs.key (D x).X (a x))
  let b := fun _ : Ω => Function.Embedding.refl (ℚ × ℚ)
  have ht : HasSet e b l := HasSet.image (hs.fixed h.data ha) _
    (windowKey h.data.capture ha.capture Jobs.item)
  let c := setRead l e b
  have hc : Timing c (fun u => D u.w) (fun u => T u.w) := h.capture
  have hi : Runs c (fun u => u.item) := HasSet.item
  let r := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hr : Timing r (fun u => D u.w) (fun u => T u.w) := h.capture
  have hj : HasJob r (fun u => D u.w) (fun u => u.item) := HasJobs.item
  refine answer h.data (HasSet.biUnion ht _ ?_) (h.data.tab _ ?_)
  · exact tasks (hc.step hs.capture ha.capture hi) hc.data
  · exact (hr.step hs.capture ha.capture (windowKey hr.data ha.capture hj)).addr hj

theorem Timing.constant (h : Timing e D T) (hs : Jobs e D s) :
    HasAnswer e D (fun x => Tile.constant (T x) (s x)) := by
  apply tile_run h.data 2 (fun x => Tile.constantStep (T x) (s x))
  intro Γ A _ p z hz l r a hl hr ha
  have hv := h.pull p hz
  have ht : Jobs z (fun y => D (p y)) (fun y => s (p y)) := hs.base hz
  exact join hv.data ha (hv.gather (ht.inner hl hr) ha)

end Low

end SAP.Runtime
