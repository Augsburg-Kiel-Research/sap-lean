/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepLedger

@[expose] public section

/-! Every saturation sample is a comparison for one of the input-only experiments. The result recovers the required prize with the original constants. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny


open Tiny.Layer (contained credit)
open Cutoff (radius Retained)
open Cells
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def experiment (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (side : Bool) (a : ℕ) : Scene.Job X (Fintype.card ι) :=
  Scene.Job.make X k ids hn all (Scene.menu X (radius X k)) (by norm_num [Scene.menu]) side a

namespace View
variable (Q : View ι) {k a : ℕ} (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hr : Q.P.r = radius Q.X k) (hd : Q.P.d = Cutoff.D k * Q.X.capacity)
    (ht : Retained Q.X k Q.P.s)

include hr ht in
theorem comparison (ha : a ∈ range Cutoff.n) :
    ∃ w, Scene.Comparison (experiment Q.X k ids hn all Q.a a) Q.scene w (Q.sweepPay k a) := by
  let D := experiment Q.X k ids hn all Q.a a
  have hc : 2*Q.P.r < Q.X.capacity := hr.symm ▸ Cutoff.radius_small Q.X k
  have hp : Q.scene.Physical Q.X D.R := by
    change Q.scene.Physical Q.X (radius Q.X k)
    rw [←hr]
    exact Q.physical hc
  obtain ⟨w,hw⟩ := hp.witnesses D.T
  refine ⟨w,⟨D.hr,D.hc,Q.listed _,hp,fun _ => Q.separate,hw⟩,rfl,?_,?_,?_⟩
  · intro g i hi t ht' ho
    exact avoids hr hi ht' (by rw [hr]; exact ho)
  · intro g l v hq
    rw [quiet hq]
    exact Q.local_bill D.T ht ids hn all l _
  intro g l v _ _
  have hh := fractional (Q := Q) hc ha D.T k g l v
  rw [hr] at hh
  exact hh

theorem retained_payment (k a : ℕ) :
    let D := experiment Q.X k ids hn all Q.a a
    credit D.T (Q.above a (D.bottom+1)) 0 (Fintype.card ι) =
      weight*Q.X.value (Q.keep a) := by
  intro D
  have hh : Q.above a (D.bottom+1) = fun i => weight*Tiny.Layer.cash Q.X (Q.keep a) i := by
    funext i
    by_cases hi : i ∈ Q.keep a
    · have h' : Q.Near i := mem_filter.mp (mem_filter.mp hi).1
      have hl : D.bottom+1 ≤ Palette.rank a (Q.scale i) :=
        D.rank_low (mem_union_left _ (Q.named h' _))
      simp [above,hi,hl,Tiny.Layer.cash]
    simp [above,hi,Tiny.Layer.cash]
  rw [hh,Tiny.Layer.credit_mul,Tiny.Layer.credit_cash,filter_true_of_mem]
  exact fun _ _ => ⟨Nat.zero_le _,D.T.ends _⟩

include hr hd ht in
theorem experiment_score (hm : 0 < Fintype.card ι) (ha : a ∈ range Cutoff.n) :
    Q.prize a ≤ Q.X.value (experiment Q.X k ids hn all Q.a a).run.tasks := by
  let D := experiment Q.X k ids hn all Q.a a
  obtain ⟨w,hs⟩ := Q.comparison ids hn all hr ht ha
  have hh := hs.score hm
  unfold sweepPay at hh
  rw [hs.sample.earnings_all,Tiny.Layer.credit_add,Tiny.Layer.credit_mul,
    Q.retained_payment ids hn all k a] at hh
  refine le_trans ?_ hh
  change _ ≤ Q.X.value Q.H + Q.X.value Q.F +
    (credit D.T (Q.bill k) 0 (Fintype.card ι) + _)
  rw [prize,←add_assoc (_ + _) _ (_ * _)]
  exact add_le_add_left (add_le_add_right (Q.total_bill D.T hr hd) _) _

end View

end SAP.Quantitative.Saturation
