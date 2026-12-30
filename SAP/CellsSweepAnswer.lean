/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepDecode

@[expose] public section

/-! The decoded record is valid for all arrivals. Interior endpoint queries use the tag, while clipped endpoint queries use the corresponding cut. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ}


theorem record_left {q : ι × Reply × Reply} (hl : l ≤ u) (hu : u < m)
    (h : q ∈ (L.record T R w l u a g).floor) :
    q.2.1.valid l u (max l (T.first q.1)) (L.Qualifier T R q.1) := by
  obtain ⟨j,hj,hx,_,hw,rfl⟩ := record_task h
  change (if T.first j < l then
      Signal.initial l u ((L.gate T R w (cutoff a g) l).retrieve j)
    else Signal.restrict l u (Signal.near (L.Qualifier T R j) m (T.first j))).valid
      l u (max l (T.first j)) (L.Qualifier T R j)
  split
  next he =>
    rw [max_eq_left he.le,retrieve (crosses_left hj hx he hw.2)]
    exact Signal.left (Signal.correct _ _ _) hl hu
  next he =>
    rw [max_eq_right (le_of_not_gt he)]
    exact Signal.near_valid _ _ hu

theorem record_right {q : ι × Reply × Reply} (hu : u < m)
    (h : q ∈ (L.record T R w l u a g).floor) :
    q.2.2.valid l u (min u (T.last q.1)) (L.Qualifier T R q.1) := by
  obtain ⟨j,hj,hx,_,hw,rfl⟩ := record_task h
  change (if u < T.last j then
      Signal.final l u ((L.gate T R w (cutoff a g) (u+1)).retrieve j)
    else Signal.restrict l u (Signal.near (L.Qualifier T R j) m (T.last j))).valid
      l u (min u (T.last j)) (L.Qualifier T R j)
  split
  next he =>
    rw [min_eq_left he.le,retrieve (crosses_left hj hx (Nat.lt_succ_iff.mpr hw.1) he)]
    exact Signal.right (Signal.correct _ _ _)
  next he =>
    rw [min_eq_right (le_of_not_gt he)]
    exact Signal.near_valid _ _ hu

theorem correct (hh : L.High T R l u (level a g)) (hw : L.Witnesses T R w)
    (hl : l ≤ u) (hu : u < m) :
    (L.record T R w l u a g).Sound T L R l u a g := by
  refine ⟨fun _ h => record_mark h,?_,fun _ => record_marks hh hw,
    fun _ => record_tasks hh hw,fun _ => record_left hl hu,fun _ => record_right hu⟩
  intro q hq
  obtain ⟨_,hj,_,hv,_,rfl⟩ := record_task hq
  exact ⟨hj,hv⟩

theorem decode_iff (hp : L.Physical X R) (hs : L.query → L.Separate X) (hr : 0 ≤ R)
    (hh : L.High T R l u (level a g)) (hw : L.Witnesses T R w)
    (hl : l ≤ u) (hu : u < m) (hi : inside T l u i) :
    L.Test X i (level a g) ↔ L.query ∧ (L.record T R w l u a g).ask T l u i :=
  (correct hh hw hl hu).test hp hs hr hh hi

end Scene
end SAP.Quantitative.Saturation
