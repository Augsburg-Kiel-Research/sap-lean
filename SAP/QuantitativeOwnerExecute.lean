/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerResult
public import SAP.CellsSweepMake

@[expose] public section

/-!
For some shift the explicit sweep obtains the required benchmark.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation Cells
open Tiny.Layer (contained)
open Path.Sweep (Here)
variable {ι : Type} [LinearOrder ι] {Q : Data ι} {c : Paint} {U : Layout Q c}
namespace Trial
variable (T : Trial U) {m : ℕ} (S : Schedule Q.X m) {a l v : ℕ} {g : ℤ}


variable [Fintype ι]
open Cutoff (radius classes Retained payment)

def job (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (d : ℚ) (side : Bool) (a : ℕ) :=
  Scene.Job.make X k ids hn all (Owner.menu X (radius X k) d) (by
    change 0 < κ ∧ κ ≤ 1/10
    norm_num [κ]) side a

theorem execute (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (d : ℚ) (listed : U.scene.Listed (Owner.menu Q.X (radius Q.X k) d))
    (hr : Q.P.r = radius Q.X k) (hs : Retained Q.X k Q.P.s)
    (hp : 0 < Q.X.value Q.P.s)
    (hH : Q.P.H = (classes Q.X k Q.P.s).H)
    (he : payment Q.P = payment (classes Q.X k Q.P.s))
    (hc : core Q = Q.X.value (classes Q.X k Q.P.s).M/2 + Q.X.value (classes Q.X k Q.P.s).I) :
    ∃ a ∈ range Cutoff.n, T.benchmark ≤ Q.X.value
      (job Q.X k ids hn all d Q.a a).run.tasks := by
  obtain ⟨a,ha,hk⟩ := T.shifted
  let D := job Q.X k ids hn all d Q.a a
  let S := Fixed.schedule Q.X ids hn all
  have ho : ∀ i, payment Q.P i ≠ 0 → ∀ A ∈ Q.P.H, ¬Q.X.Meet i A := by
    rw [he,hH]
    exact Cutoff.pay_open Q.X k Q.P.s Q.hy
  have hg (l v) : Tiny.Layer.credit D.T (payment Q.P) l v ≤ Q.X.value (D.seed l v).tasks := by
    rw [he]
    exact Cutoff.seed_score Q.X k ids hn all S Q.P.s hs Q.hy l v
  obtain ⟨w,hw⟩ := T.comparison D ha hr.symm rfl listed ho hg
  have hn' : 0 < Fintype.card ι := by
    rcases Q.P.s.eq_empty_or_nonempty with h|⟨i,_⟩
    · simp [h,Instance.value] at hp
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hv : Tiny.Layer.credit D.T (payment Q.P) 0 (Fintype.card ι) =
      (1-Cutoff.e)^2*core Q := by
    rw [he,hc,Cutoff.pay_interval Q.X k D.T Q.P.s]
    simp only [all_here]
  exact ⟨a,ha,(T.lower D D.low hw.sample hv hk).trans (hw.score hn')⟩

end Trial
end
end SAP.Quantitative.Owner
