/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerLocalPlan

@[expose] public section

/-!
Peak and minimum estimates give cumulative volume bounds at the chosen scale.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {u : Finset ι} {s : ι → ℚ} {K : ℚ}

theorem by_peak (hu : u ⊆ Q.S) (hk : 0 < K) (hp : ∀ i ∈ u, 0 < s i)
    (hs : ∀ i ∈ u, Q.s i ≤ K*s i) :
    Rack.Cumulative Q.X u s (1/2^35*K) := by
  refine ⟨hp,?_⟩
  intro v hv t ht z hz hh
  rw [mul_assoc]
  exact Q.peak _ (mul_pos hk hz) t v (hv.trans hu) ht
    (fun i hi => (hs _ (hv hi)).trans (mul_le_mul_of_nonneg_left (hh _ hi) hk.le))

theorem by_size (L : Line Q.X) (hu : u ⊆ Q.S) (hf : F ⊆ Q.floor)
    (hk : 0 < K) (hp : ∀ i ∈ u, 0 < s i) (hs : ∀ i ∈ u, Q.M F i ≤ K*s i) :
    Rack.Cumulative Q.X u s (2*K) := by
  refine ⟨hp,?_⟩
  intro v hv t ht z hz hh
  rw [mul_assoc]
  exact M_load L (mul_pos hk hz) (hv.trans hu) ht hf
    (fun i hi => (hs _ (hv hi)).trans (mul_le_mul_of_nonneg_left (hh _ hi) hk.le))

end Data

namespace Rack
variable {ι : Type} {X : Instance ι} {Z : Rack} {u : Finset ι}
    {opts opt₁ : ι → Finset Z.Id} {credit : ι → ℚ} {cap cap₁ : Z.Id → ℚ}

theorem Plan.on_side (h : Z.Plan X u opts credit cap) (d : Bool)
    (ho : ∀ i ∈ u, opts i ⊆ opt₁ i) (he : ∀ i ∈ u, ∀ p ∈ opts i, Z.dir p = d)
    (hn : ∀ p, 0 ≤ cap₁ p) (hc : ∀ p, Z.dir p = d → cap p ≤ cap₁ p) :
    Z.Plan X u opt₁ credit cap₁ := by
  obtain ⟨y,hy⟩ := h
  refine ⟨y,hy.positive,fun i hi p hp => ho i hi (hy.support i hi p hp),hy.row,?_⟩
  intro v hv t ht p
  by_cases hp : Z.dir p = d
  · exact (hy.load _ hv _ ht p).trans (mul_le_mul_of_nonneg_right (hc p hp) (Z.width_pos p).le)
  exact (sum_nonpos fun i hi => le_of_not_gt fun h =>
    hp (he i (hv hi) p (hy.support i (hv hi) p h))).trans (mul_nonneg (hn _) (Z.width_pos p).le)

def budget (Z : Rack) (d : Bool) (x : ℚ) (p : Z.Id) : ℚ := if Z.dir p = d then x else 0
theorem budget_nonneg (Z : Rack) (d : Bool) {x : ℚ} (hx : 0 ≤ x) (p : Z.Id) :
    0 ≤ Z.budget d x p := by unfold budget; split <;> first | assumption | exact le_rfl
theorem budget_eq (Z : Rack) (d : Bool) (x : ℚ) (p : Z.Id) (hp : Z.dir p = d) :
    Z.budget d x p = x := ite_eq_left hp

end Rack
end
end SAP.Quantitative.Owner
