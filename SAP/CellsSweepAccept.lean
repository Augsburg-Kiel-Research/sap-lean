/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepJunction

@[expose] public section

/-! At a comparison slot, a projected frame passes every check provided the threshold keeps the actual pairs. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}


theorem projected_tall_valid (h : L.Physical X R) (hr : 0 ≤ R) (hM : L.Listed M)
    (hp : ∀ A j, L.Paired T t A j → x ≤ X.height j) (ha : L.TallAt T t A)
    (hw : L.Witnesses T R w) :
    (L.tallTag A (w A)).Valid T R M (L.projection T R w x t) := by
  refine ⟨hM.tall A ha.1,ha.2,(hw.tall A ha.1).1,h.tall A ha.1,h.clear A ha.1,h.wide A ha.1,
    ⟨(h.tall_min A ha.1).1,ha.least h,ha.bound⟩,?_,meter_eq h hr ha,?_⟩
  · intro e
    change t = w A at e
    rw [e]
    exact (hw.tall A ha.1).2
  rcases least_cases T L R t (r X) with he|⟨B,hb,e⟩|⟨B,k,hk,e⟩
  · exact .inl (le_antisymm ha.bound ((h.tall A ha.1).2.2.trans_eq he.symm))
  · rw [← ha.eq h.toFeasible hb] at e
    exact .inl e.symm
  obtain rfl := ha.eq h.toFeasible hk.1
  refine .inr ⟨_,projection_floor.mpr
    ⟨k,hk.2.1.1,extended_here L R hk.2.1.2,hp _ _ hk,rfl⟩,hk.2.1.2,?_,e⟩
  change (1-M.κ)*r X A ≤ X.height k
  rw [← hM.type]
  exact hk.2.2.2

open Signal

theorem projected_floor_valid (h : L.Physical X R) (hr : 0 ≤ R) (hM : L.Listed M)
    (ht : t < m) (hj : j ∈ L.F) (he : L.extended T R j t) (hw : L.Witnesses T R w) :
    (L.crossing T R j (w j) t).Valid T R M (L.projection T R w x t) := by
  have hs := start_spec (Signal.correct (L.Qualifier T R j) m (T.first j))
  have hu := stop_spec (show T.last j+1 ≤ m from T.ends _)
    (Signal.correct (L.Qualifier T R j) _ _)
  have hc := crossing_steps (w j) he ht
  refine ⟨hM.floor j hj,hs.1,⟨hu.1,hu.2.1⟩,(hw.floor j hj).1,h.body _ hj,h.walls _ hj,
    ⟨(h.floor_min _ hj).1,he.least h hr hj⟩,h.thin hj,?_,?_,?_,he,
    hc.2.2.1.congr meter_iff.symm,hc.2.2.2.1,hc.2.2.2.2.1,fun hn hp => he.outside hn (meter_iff.mp hp)⟩
  · intro e
    change t = w j at e
    rw [e]
    obtain ⟨_,e,A,hp,h'⟩ := hw.floor j hj
    refine ⟨e,_,projection_tall.mpr ⟨A,hp.1,rfl⟩,?_,h'⟩
    change (1-M.κ)*r X A ≤ X.height j
    rw [← hM.type]
    exact hp.2.2.2
  · intro e
    have hh : 0 < t → L.Qualifier T R j (t-1) := by
      change L.firstSlot T R j = t at e
      rw [← e]
      exact hs.2.1
    refine ⟨init_past_eq hh,?_⟩
    intro ht'
    change reaches X j (L.prior T R t)
    change 0 < t at ht'
    rw [prior,ite_eq_right ht'.ne']
    exact meter_iff.mpr (hh ht')
  intro e
  have hh : t+1 < m → L.Qualifier T R j (t+1) := by
    change L.afterSlot T R j = t+1 at e
    rw [← e]
    exact hu.2.2.1
  exact ⟨init_future_eq ht hh,fun h => meter_iff.mpr (hh h)⟩

theorem projection_valid (h : L.Physical X R) (hr : 0 ≤ R) (hM : L.Listed M)
    (hp : ∀ A j, L.Paired T t A j → x ≤ X.height j) (hs : L.query → L.Separate X)
    (ht : t < m) (hw : L.Witnesses T R w) : (L.projection T R w x t).Valid T R M := by
  refine ⟨ht,least_top _ _ _ _ _,projection_tall_size h.toFeasible,?_,?_,?_,?_,?_⟩
  · intro he
    have ha {i} (hi : L.TallAt T t i) : False := by
      have hh := projection_tall (R := R) (w := w) (x := x) |>.mpr ⟨i,hi,rfl⟩
      rw [he] at hh
      contradiction
    constructor
    · rcases least_cases T L R t (r X) with e|⟨A,hA,_⟩|⟨A,j,hA,_⟩
      · exact e
      · exact False.elim (ha hA)
      exact False.elim (ha hA.1)
    change L.meter T R t = none
    rw [meter,ite_eq_right]
    rintro ⟨i,hi⟩
    exact ha (mem_filter.mp hi)
  · intro d hd
    obtain ⟨A,hA,rfl⟩ := projection_tall.mp hd
    exact projected_tall_valid h hr hM hp hA hw
  · intro f hf
    obtain ⟨j,hj,he,_,rfl⟩ := projection_floor.mp hf
    exact projected_floor_valid h hr hM ht hj he hw
  · intro d hd f hf
    obtain ⟨A,hA,rfl⟩ := projection_tall.mp hd
    obtain ⟨j,hj,_,_,rfl⟩ := projection_floor.mp hf
    refine ⟨?_,fun hh => h.split _ hj _ hA.1 (hh.meet hA.2),?_⟩
    · intro he
      change j = A at he
      exact (h.neighbors _ hj).1 (he.symm ▸ hA.1)
    intro hh hc
    change (1-M.κ)*r X A ≤ X.height j at hc
    rw [← hM.type] at hc
    exact Paired.bound (L := L) (T := T) (A := A) (j := j) ⟨hA,⟨hj,hh⟩,hh.meet hA.2,hc⟩
  intro f hf z hz
  obtain ⟨j,hj,_,_,rfl⟩ := projection_floor.mp hf
  obtain ⟨k,hk,_,_,rfl⟩ := projection_floor.mp hz
  constructor
  · intro e
    change j = k at e
    rw [e]
  intro hn hj' hk'
  exact ⟨h.stack _ hj _ hk hn (hj'.meet hk'),fun hq =>
    hs (hM.tests.trans hq) _ hj _ hk hn (hj'.meet hk')⟩

end Scene
end SAP.Quantitative.Saturation
