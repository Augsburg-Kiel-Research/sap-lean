/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepBodies

@[expose] public section

/-! All recorded minima agree with the resulting explicit placement. The witness earns its profit at a well-defined slot. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}

variable {q : ℕ → Frame ι} {s : ℕ} {v : FloorTag ι}

namespace Wired
variable (h : Wired T R M q L w)
include h


theorem pair_slack (hp : L.Paired T t A j) :
    (q t).slack ≤ r X A - X.height j := by
  obtain ⟨f,hf⟩ := h.have_floor hp.2.1
  have ht := hp.1.2.2.trans_lt (T.ends _)
  refine ((h.check ht).fits _ (h.have_tall hp.1) _ hf).slack
    (by rw [h.date ht]; exact hp.2.1.2) ?_
  have he := hp.2.2.2
  rw [h.type] at he
  exact he

theorem tall_reason (ha : L.TallAt T t A) :
    (q t).slack = r X A ∨ ∃ j, L.Paired T t A j ∧ r X A - X.height j = (q t).slack := by
  have ht := ha.2.2.trans_lt (T.ends _)
  rcases ((h.check ht).tall _ (h.have_tall ha)).reason with he|⟨f,hf,hh,hc,he⟩
  · exact .inl he
  rw [h.date ht] at hh
  exact .inr ⟨_,⟨ha,⟨(h.floor_here _ ht _ hf).1,hh⟩,hh.meet ha.2,by rw [h.type]; exact hc⟩,he⟩

theorem slack_eq (ht : t < m) : (q t).slack = L.slack T R t := by
  apply le_antisymm
  · rcases least_cases T L R t (r X) with he|⟨A,ha,e⟩|⟨A,j,hp,e⟩
    · exact (h.check ht).limit.trans_eq he.symm
    · exact ((h.check ht).tall _ (h.have_tall ha)).value.2.2.trans_eq e
    exact (h.pair_slack hp).trans_eq e
  rcases eq_empty_or_nonempty (q t).tall with he|⟨d,hd⟩
  · exact (least_top _ _ _ _ _).trans_eq ((h.check ht).gap he).1.symm
  have ha := (h.tall_here t ht d hd).1
  rcases h.tall_reason ha with he|⟨j,hp,e⟩
  · exact ha.bound.trans_eq he.symm
  exact hp.bound.trans_eq e

theorem tall_slot (ha : A ∈ L.H) :
    L.TallAt T (w A) A ∧ (q (w A)).slack = L.v A := by
  have hi : L.TallAt T (w A) A := ⟨ha,(h.tall_first ha).located⟩
  have ht := hi.2.2.trans_lt (T.ends _)
  exact ⟨hi,((h.check ht).tall _ (h.have_tall hi)).attained (h.date ht)⟩

theorem witnesses : L.Witnesses T R w := by
  constructor
  · intro A ha
    obtain ⟨ha',he⟩ := h.tall_slot ha
    exact ⟨ha'.2,(h.slack_eq (ha'.2.2.trans_lt (T.ends _))).symm.trans he⟩
  intro j hj
  obtain ⟨hj',he,hp⟩ := h.floor_pair hj
  exact ⟨hj',(h.slack_eq (hj'.2.trans_lt (T.ends _))).symm.trans he,hp⟩

theorem physical (hn : 0 < M.κ ∧ M.κ ≤ 1/10) : L.Physical X R := by
  refine ⟨h.feasible,by rw [h.type]; exact hn,?_,?_,?_,fun _ ha => (h.tall_first ha).clear,
    fun _ ha => (h.tall_first ha).wide,?_⟩
  · intro A ha
    have hh := (h.tall_first ha).value
    refine ⟨hh.1,hh.2.1.trans hh.2.2,?_⟩
    obtain ⟨hw,he⟩ := h.tall_slot ha
    rcases h.tall_reason hw with e|⟨j,hp,e⟩
    · exact .inl (he.symm.trans e)
    exact .inr ⟨_,hp.2.1.1,hp.2.2,e.trans he⟩
  · intro j hj
    obtain ⟨f,hf⟩ := h.floor_first hj
    obtain ⟨_,_,A,hp,e⟩ := h.floor_pair hj
    exact ⟨hf.value.1,_,hp.1.1,hp.2.2,e⟩
  · intro A ha j hj hp
    obtain ⟨t,hj',ha'⟩ := overlap T hp.1
    have hh : L.Paired T t.val A j := ⟨⟨ha,ha'⟩,⟨hj,hj'⟩,hp⟩
    obtain ⟨f,hf⟩ := h.have_floor hh.2.1
    exact ⟨((h.check t.isLt).tall _ (h.have_tall hh.1)).value.2.1.trans (h.pair_slack hh),
      ((h.check t.isLt).floor _ hf).value.2.trans (h.pair_slack hh)⟩
  intro j hj
  obtain ⟨f,hf⟩ := h.floor_first hj
  exact hf.walls

theorem reading_eq (hp : L.Physical X R) (hr : 0 ≤ R) (ht : t < m) :
    (q t).reading = L.meter T R t := by
  by_cases ha : ∃ A, L.TallAt T t A
  · obtain ⟨A,ha⟩ := ha
    rw [meter_eq hp hr ha,←h.slack_eq ht]
    exact ((h.check ht).tall _ (h.have_tall ha)).reading
  have he : (q t).tall = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hd => ha ⟨_,(h.tall_here _ ht _ hd).1⟩
  rw [((h.check ht).gap he).2,meter,ite_eq_right]
  rintro ⟨i,hi⟩
  exact ha ⟨i,mem_filter.mp hi⟩

theorem previous_eq (hp : L.Physical X R) (hr : 0 ≤ R) (ht : t < m) :
    (q t).previous = L.prior T R t := by
  cases t with
  | zero => exact h.start ht
  | succ t =>
    have he := congrArg Fence.previous (h.link t (Nat.zero_le _) (by omega))
    exact he.symm.trans (h.reading_eq hp hr (by omega : t < m))

theorem following_eq (hp : L.Physical X R) (hr : 0 ≤ R) (ht : t < m) :
    (q t).following = L.meter T R (t+1) := by
  by_cases ht' : t+1 < m
  · have he := congrArg Fence.following (h.link t (Nat.zero_le _) (by omega))
    exact he.trans (h.reading_eq hp hr ht')
  rw [show t = m-1 by omega,h.stop (by omega),meter,ite_eq_right]
  rintro ⟨i,hi⟩
  have he := (mem_filter.mp hi).2.2.trans_lt (T.ends _)
  omega

end Wired

end Scene
end SAP.Quantitative.Saturation
