/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerSampling

@[expose] public section

/-!
The sampled floor profit, easy requests, difficult requests and boundary loss satisfy all three hypotheses of the final arithmetic comparison.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Lower (avg)
namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι) (L : Line Q.X)
    (hp : 0 < Q.X.value Q.P.s) {a : ℕ} (ha : a ∈ range mesh.N)

def net (c : Paint) := wt Q.P (Q.hard c) + wt Q.P (Q.easy c)

include hp L in
theorem net_avg :
    (1-8*p)*p*wt Q.P (Q.inside a) ≤ avg fun f => Q.net (Q.draw ha f) := by
  let g (f : Q.Flags a) (i : ι) := i ∈ Q.easy (Q.draw ha f) ∨ i ∈ Q.hard (Q.draw ha f)
  refine le_trans (Saturation.Sample.lower Q.P hp (U := Q.inside a) g ?_)
    (Saturation.Sample.mono ?_)
  · intro i hi
    obtain ⟨hs,hx⟩ := mem_filter.mp hi
    obtain ⟨W,hw,hn,hh⟩ := protected_bin L ha hs hx
    have hu := Saturation.Sample.exclude (L := 2^19) (Q.side_mem hs) hn hw
    rw [prob] at hu
    refine le_trans (by norm_num [p]) (hu.trans (Saturation.Sample.mono ?_))
    intro f
    by_cases he : Saturation.Sample.color f (bin a (Q.s i)) ∧ ∀ j ∈ W, ¬Saturation.Sample.color f j
    · have ht : g f i := hh (Q.draw ha f) rfl he.1 he.2
      rw [Saturation.Sample.ind_true he,Saturation.Sample.ind_true ht]
    rw [Saturation.Sample.ind_false he]
    exact Saturation.Sample.pos _
  · intro f
    let c := Q.draw ha f
    have hu : (Q.inside a).filter (g f) ⊆ Q.hard c ∪ Q.easy c :=
      fun i hi => mem_union.mpr ((mem_filter.mp hi).2).symm
    have hd : Disjoint (Q.hard c) (Q.easy c) := disjoint_left.mpr
      fun _ hh he => (mem_filter.mp he).2 (mem_filter.mp hh).2.1
    exact (Price.mono Q.P hp hu).trans_eq (Price.union Q.P hd)

def recovery (L : Line Q.X) (hp : 0 < Q.X.value Q.P.s)
    (hs : wt Q.P (Q.outside a) ≤ binLoss*wt Q.P (Q.side Q.a)) (H base : ℝ) :
    Recovery H (wt Q.P Q.floor) (wt Q.P (Q.side Q.a)) base where
  F := avg fun f => wt Q.P (Q.selected (Q.draw ha f))
  G := avg fun f => wt Q.P (Q.easy (Q.draw ha f))
  D := avg fun f => wt Q.P (Q.hard (Q.draw ha f))
  W := avg fun f => wt Q.P (Q.border (Q.draw ha f))
  explicit := Q.explicit_avg hp ha
  boundary := by
    refine (Q.border_avg hp ha).trans ?_
    have he := mul_le_mul_of_nonneg_left hs (by norm_num [p] : 0 ≤ p)
    exact he.trans_eq (by ring)
  obstructed := by
    have hh := Q.net_avg L hp ha
    unfold net at hh
    rw [Saturation.Sample.add] at hh
    refine le_trans ?_ hh
    have hz : 0 ≤ wt Q.P (Q.outside a) := by
      rw [Saturation.Sample.atoms]
      exact sum_nonneg fun i _ => Saturation.Sample.atom_nonneg Q.P hp i
    have hx := Q.split a
    norm_num [p,binLoss] at hs ⊢
    linarith only [hs,hz,hx]

end Data
end
end SAP.Quantitative.Owner
