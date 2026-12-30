/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerSpread

@[expose] public section

/-!
A uniform reservation on geometric intervals consumes capacity controlled by the local density.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
namespace Rack
variable {ι : Type} {X : Instance ι} {Z : Rack} {u : Finset ι}
    {opts opt₁ opt₂ : ι → Finset Z.Id} {credit credit₁ credit₂ : ι → ℚ}
    {cap cap₁ cap₂ : Z.Id → ℚ}


variable {rate K l r q : ℚ} {m : ℕ} {scale : ι → ℚ}

theorem uniform (h : Cumulative X u scale K)
    (hl : 0 < l) (hr : 0 < r) (hm : r ≤ l*(101/100)^m) (hq : 0 < q)
    (hc : 0 ≤ rate) (hcredit : ∀ i ∈ u, credit i = rate)
    (hw : ∀ i ∈ u, q * scale i ≤ (opts i).sum Z.width)
    (hb : ∀ i ∈ u, ∀ p ∈ opts i, l*scale i ≤ Z.left p ∧ Z.left p ≤ r*scale i)
    (hk : ∀ p, (1+m/100)*K*(rate/q) ≤ cap p) :
    Z.Plan X u opts credit cap := by
  let y (i : ι) := Z.distribute (opts i) Z.width (rate*X.height i)
  have hy (i : ι) (hi : i ∈ u) : 0 < (opts i).sum Z.width :=
    (mul_pos hq (h.pos _ hi)).trans_le (hw _ hi)
  refine ⟨y,fun i _ p => dist_pos (fun p => (Z.width_pos p).le) (mul_nonneg hc (X.pos i).le),
    fun _ _ _ hp => dist_mem hp,?_,?_⟩
  · intro i hi
    rw [hcredit i hi]
    exact dist_sum (hy _ hi)
  intro v hv t ht p
  let w := v.filter (fun i => p ∈ opts i)
  have hs : w ⊆ v := filter_subset _ _
  have he : (∑ i ∈ v, y i p) = ∑ i ∈ w, y i p :=
    (sum_subset hs (fun i hi hn => dist_zero (fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)))).symm
  have hd := h.local_sum hl hr hm (hs.trans hv) (fun _ hi => ht _ (hs hi)) (Z.left_pos p)
    (fun i hi => hb i (hv (hs hi)) p (mem_filter.mp hi).2)
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hd (div_nonneg hc hq.le)).trans (hk p)) (Z.width_pos p).le)
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  have hu := hv (hs hi)
  unfold y
  rw [dist_at (mem_filter.mp hi).2]
  apply mul_le_mul_of_nonneg_right _ (Z.width_pos p).le
  apply (div_le_div_of_nonneg_left (mul_nonneg hc (X.pos i).le)
    (mul_pos hq (h.pos i hu)) (hw i hu)).trans
  rw [div_mul_div_comm,mul_comm rate,mul_comm q]

end Rack
end
end SAP.Quantitative.Owner
