/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsShift

@[expose] public section

/-! Move every surviving task without a remaining tall neighbor into the ordinary gap comparison. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

open Cutoff Tiny.Layer Cells
def subset := Q.P.rest ∪ Q.H

theorem sub : Q.subset ⊆ Q.P.s :=
  union_subset (filter_subset _ _) (fun _ h => (propsH h).2.1)

theorem marked {k : ℕ} (hr : Q.P.r = radius Q.X k) :
    (classes Q.X k Q.subset).H = Q.H := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    change Q.X.capacity - Q.X.height i ≤ radius Q.X k at h'
    rw [←hr] at h'
    exact (mem_union.mp h).resolve_left fun e => (mem_filter.mp e).2 h'
  · intro h
    exact mem_filter.mpr ⟨mem_union_right _ h,
      ((Classes.mem_tall (propsH h).1).2.trans_eq hr)⟩

theorem rest {k : ℕ} (hr : Q.P.r = radius Q.X k) :
    (classes Q.X k Q.subset).rest = Q.P.rest := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact (mem_union.mp h).resolve_right fun e =>
      h' ((Classes.mem_tall (propsH e).1).2.trans_eq hr)
  · intro h
    exact mem_filter.mpr ⟨mem_union_left _ h,fun hh => (mem_filter.mp h).2 (hh.trans_eq hr.symm)⟩

theorem medium {k : ℕ} (hr : Q.P.r = radius Q.X k) (hd : Q.P.d = Cutoff.D k*Q.X.capacity) :
    (classes Q.X k Q.subset).M = Q.P.M := by
  rw [Classes.M,Q.rest hr,Classes.M,hd]; rfl

theorem central {k : ℕ} (hr : Q.P.r = radius Q.X k) (hd : Q.P.d = Cutoff.D k*Q.X.capacity) :
    Q.P.I ∪ Q.transfer ⊆ (classes Q.X k Q.subset).I := by
  have he : (classes Q.X k Q.subset).small = Q.P.small := by
    rw [Classes.small,Q.rest hr,Classes.small,hd]; rfl
  conv_rhs => rw [Classes.I,he]
  intro i hi
  have h (u : ((classes Q.X k Q.subset).marks i).Nonempty) : (Q.live i).Nonempty := by
    obtain ⟨j,hj⟩ := u
    obtain ⟨ht,hm⟩ := mem_filter.mp hj
    rw [Q.marked hr] at ht
    exact ⟨j,alive.mpr ⟨ht,hm⟩⟩
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hs,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs,fun hh =>
      hn ((h hh).mono (show Q.live i ⊆ Q.P.marks i from inter_subset_left))⟩
  · obtain ⟨hs,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp (propsS hs).2.1).1,fun hh => hn (h hh)⟩

theorem central_gain {k : ℕ} (hr : Q.P.r = radius Q.X k) (hd : Q.P.d = Cutoff.D k*Q.X.capacity) :
    Q.X.value Q.P.I + Q.X.value Q.transfer ≤ Q.X.value (classes Q.X k Q.subset).I := by
  have h : Disjoint Q.P.I Q.transfer := by
    exact disjoint_left.mpr fun _ hi hj =>
      (mem_filter.mp hi).2 (mem_filter.mp (propsS (mem_filter.mp hj).1).2.1).2
  exact le_trans (sum_union h).ge (Q.X.value_mono (Q.central hr hd))

variable [Fintype ι] {k : ℕ} {m : ℕ}
    (T : Schedule Q.X m) (hr : Q.P.r = radius Q.X k) (hd : Q.P.d = Cutoff.D k*Q.X.capacity)
    (ht : Retained Q.X k Q.P.s) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

def bill (k : ℕ) := payment (classes Q.X k Q.subset)

include hr in
omit [Fintype ι] in
theorem open_bill : ∀ i, Q.bill k i ≠ 0 → ∀ A ∈ Q.H, ¬Q.X.Meet i A := by
  rw [←Q.marked hr]
  exact pay_open Q.X k Q.subset (Q.hy.restrict Q.sub)

include ht in
theorem local_bill (l u : ℕ) :
    credit T (Q.bill k) l u ≤ Q.X.value (seed Q.X k ids hn all T l u).tasks :=
  seed_score _ _ _ _ _ _ _ (fun i hi => ht i (Q.sub hi)) (Q.hy.restrict Q.sub) _ _

include hr hd in
theorem total_bill :
    (1-e)^2*(Q.X.value Q.P.M/2 + Q.X.value Q.P.I + Q.X.value Q.transfer) ≤
      credit T (Q.bill k) 0 m := by
  have hu (t : Finset ι) : t.filter (contained T 0 m) = t :=
    filter_true_of_mem fun i _ => ⟨Nat.zero_le _,T.ends i⟩
  unfold bill
  rw [pay_interval,hu,hu,Q.medium hr hd]
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (Q.central_gain hr hd) _) (sq_nonneg _)

include hr hd ht in
theorem gap :
    ∃ b ∈ gapAnswers Q.X k ids hn all Q.H,
      (1-e)^2*(Q.X.value Q.P.M/2 + Q.X.value Q.P.I + Q.X.value Q.transfer) ≤ Q.X.value b.tasks := by
  obtain ⟨b,hb,hv⟩ := gap_score Q.X k Q.subset ids hn all
    (fun i hi => ht i (Q.sub hi)) (Q.hy.restrict Q.sub)
  rw [Q.marked hr] at hb
  rw [Q.medium hr hd] at hv
  refine ⟨b,hb,le_trans ?_ hv⟩
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (Q.central_gain hr hd) _) (sq_nonneg _)

end View
end
end SAP.Quantitative.Saturation
