/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepLocal

@[expose] public section

/-! At each end of an extended interval the adjoining meter determines the initial register. The inward step then has a unique solution. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}

namespace Signal
variable {p : ℕ → Prop} [DecidablePred p] {q q' : Reply}

def prev (t : ℕ) := if t = 0 then none else some (t-1)
def nextAt (m t : ℕ) := if t = m then none else some t

omit [DecidablePred p] in
theorem init_past (h : 0 < t → p (t-1)) : Before p t (prev t) := by
  cases t with
  | zero => simp [Before,prev]
  | succ t =>
    refine ⟨?_,fun i hi _ => ⟨t,rfl,Nat.lt_succ_iff.mp hi⟩⟩
    intro i hi
    have e : t = i := Option.mem_some_iff.mp hi
    subst i
    exact ⟨Nat.lt_succ_self _,h (Nat.succ_pos _)⟩

omit [DecidablePred p] in
theorem init_future (ht : t ≤ m) (h : t < m → p t) : After p m t (nextAt m t) := by
  unfold nextAt
  split
  next e =>
    exact ⟨fun _ hi => by contradiction,
      fun i hi hu _ => False.elim (not_lt_of_ge (e ▸ hi) hu)⟩
  next e =>
    refine ⟨?_,fun i hi _ _ => ⟨t,rfl,hi⟩⟩
    intro i hi
    obtain rfl := Option.mem_some_iff.mp hi
    exact ⟨le_rfl,lt_of_le_of_ne ht e,h (lt_of_le_of_ne ht e)⟩

theorem init_past_eq (h : 0 < t → p (t-1)) : (scan p m t).left = prev t :=
  (correct _ m t).past.unique (init_past h)

theorem init_future_eq (ht : t ≤ m) (h : t < m → p t) :
    (scan p m t).right = nextAt m t :=
  (correct _ m t).future.unique (init_future ht h)

theorem Joins.congr {p' : ℕ → Prop} [DecidablePred p'] (h : Joins p t q q')
    (he : p t ↔ p' t) : Joins p' t q q' := by
  simpa only [Joins,slide,he] using h

end Signal

theorem meter_iff : reaches X j (L.meter T R t) ↔ L.Qualifier T R j t := by
  have he : (L.H.filter fun i => Here T i t).Nonempty ↔ ∃ A, L.TallAt T t A := by
    exact ⟨fun ⟨i,hi⟩ => ⟨i,mem_filter.mp hi⟩,fun ⟨i,hi⟩ => ⟨i,mem_filter.mpr ⟨hi.1,hi.2⟩⟩⟩
  unfold meter Qualifier
  split
  next h => simp [reaches,he.mp h]
  next h => simp [reaches,mt he.mpr h]

theorem meter_eq (h : L.Physical X R) (hr : 0 ≤ R) (ha : L.TallAt T t A) :
    L.meter T R t = some (min (L.band A) (L.slack T R t)) := by
  rw [meter,ite_eq_left ⟨A,mem_filter.mpr ⟨ha.1,ha.2⟩⟩]
  congr 1
  apply le_antisymm (le_min ha.bound (h.width_bounds T hr t).2)
  rcases least_cases T L R t L.band with he|⟨B,hb,e⟩|⟨B,k,hp,e⟩
  · exact min_le_of_right_le ((least_top _ _ _ _ _).trans_eq he.symm)
  · rw [← ha.eq h.toFeasible hb] at e
    exact min_le_of_left_le e.le
  exact min_le_of_right_le (hp.bound.trans_eq e)

end Scene
end SAP.Quantitative.Saturation
