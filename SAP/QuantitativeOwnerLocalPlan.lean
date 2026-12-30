/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerOptions

@[expose] public section

/-!
Greedy reservation for requests at nearby scales sharing a whole cell.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
set_option exponentiation.threshold 2048

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}
variable {Z : Rack} {u : Finset ι} {credit : ι → ℚ} {cap : Z.Id → ℚ}

theorem significant {d : Bool} (hi : i ∈ Q.hard c) (hl : E.Large i)
    (hf : E.layout.Free i d (8/100*E.target i) (92/100*E.target i)) :
    E.layout.Band i (E.target i) (8/100) (92/100) d := by
  obtain ⟨hp,_,he,_⟩ := E.bounds (Data.hard_case hi).small
  have hw : E.w i/2^20 ≤ E.target i := hl.2
  refine ⟨hf,?_,?_,?_⟩
  · change E.w i/2^55 ≤ _
    linarith only [hp,hw]
  · change _ ≤ E.w i
    linarith only [hp,he]
  change E.w i ≤ _
  linarith only [hw]

theorem local_plan {key : ι → ℚ} {d : Bool} {rate cost mult : ℚ}
    (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hc : 0 < rate) (hm : 0 ≤ cost) (hn : ∀ p, 0 ≤ cap p)
    (hs : ∀ p, Z.dir p = d → cost ≤ cap p)
    (hb : rate*mult ≤ cost*(8395/10000))
    (hr : ∀ i ∈ u, credit i = rate)
    (hf : ∀ i ∈ u, E.layout.Band i (E.target i) (8/100) (92/100) d)
    (h : ∀ i ∈ u, ∀ v ⊆ u, (∀ j ∈ v, E.Near i j ∧ key j ≤ key i) →
      v.sum Q.X.height ≤ mult*E.target i) : E.layout.Can Z u credit cap := by
  let opts := fun i => Z.cells d (8/100*E.target i) (92/100*E.target i)
  have hw (i : ι) (hi : i ∈ u) : (8395/10000)*E.target i ≤ (opts i).sum Z.width :=
    (hf i hi).width (hu i hi) (by norm_num)
  have hp (i : ι) (hi : i ∈ u) := (E.bounds (hu i hi).1).1
  have he (i : ι) (hi : i ∈ u) : (opts i).Nonempty := by
    have hh := (mul_pos (by norm_num : (0:ℚ)<8395/10000) (hp i hi)).trans_le (hw i hi)
    by_contra! h
    rw [h,sum_empty] at hh
    exact lt_irrefl _ hh
  have hy : Z.Plan Q.X u opts credit cap := by
    refine Rack.greedy key (fun i hi => (hr i hi).symm ▸ hc) hn he ?_
    intro i hi v hv hj
    have hs' : v.sum Q.X.height ≤ mult*E.target i := by
      apply h i hi v hv
      intro j hj'
      obtain ⟨hm,hk,p,ha,hb⟩ := hj _ hj'
      obtain ⟨_,ha₁,ha₂⟩ := Z.mem.mp ha
      obtain ⟨_,hb₁,hb₂⟩ := Z.mem.mp hb
      exact ⟨⟨hm,by linarith only [ha₁,hb₂,Z.left_lt p,hp j (hv hj')],
        by linarith only [hb₁,ha₂,Z.left_lt p,hp i hi]⟩,hk⟩
    calc
      _ = rate * v.sum Q.X.height := by
        rw [mul_sum]
        exact sum_congr rfl fun j hj => congrArg (· * Q.X.height j) (hr _ (hv hj))
      _ ≤ rate*(mult*E.target i) := mul_le_mul_of_nonneg_left hs' hc.le
      _ ≤ cost*((8395/10000)*E.target i) := by
        rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb (hp i hi).le
      _ ≤ cost*((opts i).sum Z.width) := mul_le_mul_of_nonneg_left (hw i hi) hm
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
          (hs p (Z.mem.mp hp).1) (Z.width_pos p).le
  exact hy.relax (fun i hi => (hf _ hi).support (hu _ hi)) (fun _ _ => rfl) (fun _ => le_rfl)

end Event
end
end SAP.Quantitative.Owner
