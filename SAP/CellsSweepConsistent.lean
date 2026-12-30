/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepEvent

@[expose] public section

/-! On the overlap of two known traces the qualification test has one value, regardless of any third task. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def Separate (L : Scene ι) (X : Instance ι) :=
  ∀ j ∈ L.F, ∀ k ∈ L.F, j ≠ k → X.Meet j k → X.height j ≤ X.height k →
    X.height j ≤ L.u k / 2^100

def direct (L : Scene ι) (X : Instance ι) (A j : ι) :=
  (1-1/2^146)*L.band A ≤ X.height j ∨ L.Pair X A j

theorem Paired.near (h : L.Physical X R) (hp : L.Paired T t A j) :
    r X A - X.height j ≤ X.height j / 9 := by
  have hn := (h.tall_min A hp.1.1).1.trans (h.tall_min A hp.1.1).2.1
  linarith only [hp.2.2.2,mul_le_mul_of_nonneg_right h.narrow.2 hn]

theorem Physical.direct (h : L.Physical X R) (hs : L.Separate X)
    (hr : 0 ≤ R) (ha : L.TallAt T t A) (hj : L.FloorAt T t j) :
    L.Qualifier T R j t ↔ L.direct X A j := by
  have hw := (h.width_bounds T hr t).1
  have hm {x y : ℚ} (e : x ≤ y) := mul_le_mul_of_nonneg_left e
    (by norm_num : (0:ℚ) ≤ 1-1/2^146)
  constructor
  · intro hq
    rcases least_cases T L R t L.band with he|⟨B,hb,e⟩|⟨B,k,hp,e⟩
    · exact .inl ((hm (((h.wide _ ha.1).2.trans (h.tall _ ha.1).2.2).trans_eq he.symm)).trans hq.2)
    · rw [← ha.eq h.toFeasible hb] at e
      exact .inl ((hm e.le).trans hq.2)
    · obtain rfl := ha.eq h.toFeasible hp.1
      by_cases he : j = k
      · exact .inr (he.symm ▸ hp.2.2)
      have hd := h.stack_bound ha.1 hj.1 hp.2.1.1 (hj.2.meet ha.2) hp.2.2.1 he
        (hj.2.meet hp.2.1.2)
      have hh := hs j hj.1 k hp.2.1.1 he (hj.2.meet hp.2.1.2)
        (by linarith only [hp.near h,hd,X.pos k])
      exact False.elim (by linarith only [hq.2,hh,hp.2.1.least h,hw,X.pos j])
  intro hd
  refine ⟨⟨A,ha⟩,?_⟩
  rcases hd with hh|hp
  · exact (hm ha.bound).trans hh
  have hh : L.Paired T t A j := ⟨ha,hj,hp⟩
  exact (hm (hh.bound.trans (hh.near h))).trans (by linarith only [X.pos j])

end Scene
end SAP.Quantitative.Saturation
