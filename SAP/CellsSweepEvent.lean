/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepWitness

@[expose] public section

/-! The geometric tests reduce to slot predicates even for ties, inherited names and skipped gaps. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

theorem Physical.slack_ge (T : Schedule X m) (h : L.Physical X R) (hr : 0 ≤ R) (t : ℕ) :
    0 ≤ L.slack T R t := by
  rcases least_cases T L R t (r X) with he|⟨A,ha,_⟩|⟨A,j,hp,_⟩
  · exact hr.trans_eq he.symm
  · exact (h.tall_min A ha.1).1.trans (ha.least h)
  exact (h.tall_min A hp.1.1).1.trans (hp.1.least h)

theorem Physical.width_bounds (T : Schedule X m) (h : L.Physical X R)
    (hr : 0 ≤ R) (t : ℕ) : L.slack T R t / 2^96 ≤ L.width T R t ∧
      L.width T R t ≤ L.slack T R t := by
  have hh : L.slack T R t / 2^96 ≤ L.slack T R t := by
    linarith only [h.slack_ge T hr t]
  constructor
  · rcases least_cases T L R t L.band with he|⟨A,ha,e⟩|⟨A,j,hp,e⟩
    · exact (hh.trans (least_top _ _ _ _ _)).trans_eq he.symm
    · exact ((div_le_div_of_nonneg_right (show L.slack T R t ≤ r X A from ha.bound)
        (by norm_num : (0:ℚ) ≤ 2^96)).trans (h.wide _ ha.1).1).trans_eq e
    exact (hh.trans hp.bound).trans_eq e
  rcases least_cases T L R t (r X) with he|⟨A,ha,e⟩|⟨A,j,hp,e⟩
  · exact (least_top T L R t _).trans_eq he.symm
  · exact (ha.bound.trans (h.wide _ ha.1).2).trans_eq e
  exact hp.bound.trans_eq e

theorem Physical.finds (T : Schedule X m) (h : L.Physical X R) (i : ι) (x : ℚ) :
    L.Finds X i x ↔ ∃ t : Fin m, Here T i t.val ∧
      (∃ A, L.TallAt T t.val A) ∧ L.slack T R t.val < x := by
  constructor
  · rintro ⟨A,ha,hm,hq⟩
    rcases hq with hq|⟨j,hj,hij,hp,hq⟩
    · obtain ⟨t,hi,ha'⟩ := overlap T hm
      have hh : L.TallAt T t.val A := ⟨ha,ha'⟩
      exact ⟨t,hi,⟨A,hh⟩,hh.bound.trans_lt hq⟩
    obtain ⟨t,hi,hj',ha'⟩ := triple T hij hp.1 hm
    have hh : L.Paired T t.val A j := ⟨⟨ha,ha'⟩,⟨hj,hj'⟩,hp⟩
    exact ⟨t,hi,⟨A,hh.1⟩,hh.bound.trans_lt hq⟩
  rintro ⟨t,hi,⟨A,ha⟩,he⟩
  rcases least_cases T L R t.val (r X) with hd|⟨B,hb,e⟩|⟨B,j,hp,e⟩
  · exact ⟨A,ha.1,hi.meet ha.2,.inl (((h.tall _ ha.1).2.2.trans_eq hd.symm).trans_lt he)⟩
  · exact ⟨B,hb.1,hi.meet hb.2,.inl (e.trans_lt he)⟩
  exact ⟨B,hp.1.1,hi.meet hp.1.2,.inr
    ⟨j,hp.2.1.1,hi.meet hp.2.1.2,hp.2.2,e.trans_lt he⟩⟩

def Qualifier (L : Scene ι) (T : Schedule X m) (R : ℚ) (j : ι) (t : ℕ) :=
  (∃ A, L.TallAt T t A) ∧ (1-1/2^146)*L.width T R t ≤ X.height j

theorem Physical.qualifies (T : Schedule X m) (h : L.Physical X R) (i j : ι) :
    L.Qualifies X i j ↔ ∃ t : Fin m, Here T i t.val ∧ L.Qualifier T R j t.val := by
  have hu {s u : ℚ} (e : s ≤ u) := mul_le_mul_of_nonneg_left e
    (by norm_num : (0:ℚ) ≤ 1-1/2^146)
  constructor
  · rintro ⟨A,ha,hm,hq⟩
    rcases hq with hq|⟨k,hk,hik,hp,hq⟩
    · obtain ⟨t,hi,ha'⟩ := overlap T hm
      have hh : L.TallAt T t.val A := ⟨ha,ha'⟩
      exact ⟨t,hi,⟨A,hh⟩,(hu hh.bound).trans hq⟩
    obtain ⟨t,hi,hk',ha'⟩ := triple T hik hp.1 hm
    have hh : L.Paired T t.val A k := ⟨⟨ha,ha'⟩,⟨hk,hk'⟩,hp⟩
    exact ⟨t,hi,⟨A,hh.1⟩,(hu hh.bound).trans hq⟩
  rintro ⟨t,hi,⟨A,ha⟩,he⟩
  rcases least_cases T L R t.val L.band with hd|⟨B,hb,e⟩|⟨B,k,hp,e⟩
  · have hh := (h.wide _ ha.1).2.trans (h.tall _ ha.1).2.2
    exact ⟨A,ha.1,hi.meet ha.2,.inl ((hu (hh.trans_eq hd.symm)).trans he)⟩
  · exact ⟨B,hb.1,hi.meet hb.2,.inl ((hu e.le).trans he)⟩
  exact ⟨B,hp.1.1,hi.meet hp.1.2,.inr
    ⟨k,hp.2.1.1,hi.meet hp.2.1.2,hp.2.2,(hu e.le).trans he⟩⟩

end Scene
end SAP.Quantitative.Saturation
