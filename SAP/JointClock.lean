/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointBands
public import SAP.OuterSplit

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (Place)
open Contact.Drawing (bot top height center)

def Watch (R : Pins P y D a B) (i : ι) (t : ℚ) : Prop :=
  (i ∈ P.S → t = P.X.start (R.slot i)) ∧
  (i ∈ P.J → ∃ A ∈ P.marks i, P.residual A = P.room i ∧ P.X.Active A t)

theorem watch (R : Pins P y D a B) (i : ι) (hi : i ∈ P.S → i ∈ deleted P y D B a) :
    ∃ k, P.X.Active i (P.X.start k) ∧ Watch R i (P.X.start k) := by
  by_cases hj : i ∈ P.J
  · obtain ⟨A,hA,hmin⟩ := P.witness (mem_filter.mp hj).1
    have hm := (mem_filter.mp hA).2
    have common : ∃ k, P.X.Active i (P.X.start k) ∧ P.X.Active A (P.X.start k) := by
      rcases le_total (P.X.start i) (P.X.start A) with h|h
      · exact ⟨A,⟨h,hm.2⟩,le_rfl,P.X.valid A⟩
      · exact ⟨i,⟨le_rfl,P.X.valid i⟩,h,hm.1⟩
    obtain ⟨k,hk,ha⟩ := common
    exact ⟨k,hk,fun h => (Outer.not_joint h hj).elim,fun _ => ⟨A,hA,hmin,ha⟩⟩
  by_cases hs : i ∈ P.S
  · exact ⟨R.slot i,(R.pair _ (hi hs)).here,fun _ => rfl,fun e => (hj e).elim⟩
  exact ⟨i,⟨le_rfl,P.X.valid i⟩,fun e => (hs e).elim,fun e => (hj e).elim⟩

theorem Watch.control {t : ℚ} (hi : i ∈ P.J) (hw : Watch R i t) (_hj : j ∈ P.near)
    (act : P.X.Active j t) : P.room j ≤ P.room i := by
  obtain ⟨A,hA,e,ha⟩ := hw.2 hi
  rw [← e]
  exact P.minimum (mem_filter.mpr ⟨(mem_filter.mp hA).1,P.X.meet_of_active act ha⟩)

theorem extra (lo : i ∈ lower P y D a U)
    (hs : i ∈ P.S) : i ∈ U :=
  (mem_union.mp lo).resolve_left fun e => Outer.not_joint hs (explicit e)

end SAP.Joint
