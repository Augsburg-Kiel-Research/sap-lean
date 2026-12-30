/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerData
public import SAP.OwnerEstimate
public import SAP.JointGain

@[expose] public section

namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

open Saturation (T prelim)
noncomputable section

def baseScore (Q : Data ι) (hp : 0 < Q.X.value Q.P.s) :=
  (Q.P.mass hp).B - ((Q.P.mass hp).S - wt Q.P Q.S) - wt Q.P (Q.P.H \ Q.H) - 6*Quantitative.b

def Ready (Q : Data ι) (hp : 0 < Q.X.value Q.P.s) :=
  let H := (Q.P.mass hp).H
  let x := wt Q.P Q.floor
  let Y := wt Q.P (Q.side Q.a)
  49/100 * H ≤ x ∧ x - delta H ≤ Y ∧ Y ≤ x + delta H ∧ 2-delta H ≤ Q.baseScore hp

theorem sideWeight (Q : Data ι) : wt Q.P Q.S = wt Q.P (Q.side Q.a) + wt Q.P (Q.side (!Q.a)) := by
  apply Price.union
  refine disjoint_left.mpr fun i hi hi' => ?_
  have h := (side_dir hi).symm.trans (side_dir hi')
  cases ha : Q.a <;> rw [ha] at h <;> contradiction

theorem deleted_total (Q : Data ι) (hp : 0 < Q.X.value Q.P.s) :
    wt Q.P (T Q.P Q.y Q.D Q.a) + wt Q.P (T Q.P Q.y Q.D (!Q.a)) -
    (wt Q.P (Q.side Q.a) + wt Q.P (Q.side (!Q.a))) = Joint.loss Q.P Q.y Q.D Joint.K := by
  have he (a) : wt Q.P (Q.side a) + wt Q.P (Joint.deleted Q.P Q.y Q.D Joint.K a) =
      wt Q.P (T Q.P Q.y Q.D a) := (Joint.volume hp Joint.K a Q.y Q.D).1
  rw [← he,← he,Joint.loss]
  cases Q.a <;> simp only [Bool.not_true,Bool.not_false] <;> ring

theorem ready (Q : Data ι) (hp : 0 < Q.X.value Q.P.s)
    (h : (Q.P.mass hp).Near) (hh : 1/2^32 < (Q.P.mass hp).H)
    (hs : (Q.P.mass hp).S ≤ (Q.P.mass hp).H + 100*Quantitative.b)
    (reflect : wt Q.P (Saturation.J Q.P Q.y Q.D (!Q.a)) ≤ wt Q.P Q.floor)
    (hH : wt Q.P (Q.P.H \ Q.H) ≤ 1/2^74)
    (hJ : wt Q.P (Q.P.J \ Q.J) ≤ 1/2^74)
    (hP : Joint.loss Q.P Q.y Q.D Joint.K ≤ 1/2^90)
    (sat : ∀ a, wt Q.P (Saturation.J Q.P Q.y Q.D a) - wt Q.P (T Q.P Q.y Q.D a) ≤
      sideError (Q.P.mass hp).H) : Q.Ready hp := by
  have hj : wt Q.P Q.floor + wt Q.P (Saturation.J Q.P Q.y Q.D (!Q.a)) =
      (Q.P.mass hp).J - wt Q.P (Q.P.J \ Q.J) := by
    rw [Saturation.J_sum]
    have hx : Q.J ⊆ Q.P.J := (graph Q.P Q.y Q.D fineδ).subJ _ (covers _ _ _ _)
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (Price.diff Q.P hx))
  have hl := Joint.volume hp Joint.K Q.a Q.y Q.D
  have hr := Joint.volume hp Joint.K (!Q.a) Q.y Q.D
  have H := estimate h hh hs reflect (Saturation.T_sum Q.P Q.y Q.D Q.a hp) hj hH hJ hP
    (sat Q.a) (sat (!Q.a)) (Q.deleted_total hp).le hl.2 hr.2
  unfold Ready baseScore
  rw [sideWeight]
  exact H

end
end SAP.Quantitative.Owner.Data
