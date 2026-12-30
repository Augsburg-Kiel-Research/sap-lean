/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceSelection

@[expose] public section

/-! Charge old omissions by height and transition omissions by inward end.
The latter occur only among the two exceptional classes. -/
namespace SAP.Quantitative.Price
open Finset Position
open Tiny (clearance inward)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (V : Plan) (y : ι → ℝ)
    (D : ι → Bool) (a : Bool) (U : Finset ι) (r : ℕ)

def omitNames := ordinary P V y D a U r ∪ old P V y D r ∪ transition P V y D a r

theorem unit_bound : (unit 4000:ℝ)*K ≤ spread := by
  rw [← Rat.cast_mul,Rat.cast_le]
  have h : unit 4000 ≤ unit (156+601) := unit_anti (by decide)
  apply (mul_le_mul_of_nonneg_right h kp.le).trans
  rw [unit_add,mul_assoc,K,spread]
  simp [unit,one_div,inv_pow]

variable {P V y D a U r} {i j : ι} {k : ℤ}

theorem long_charge (hc : Chosen P V y a r j k) (hm : j ∈ P.marks i)
    (hj : j ∈ U) (hi : i ∈ P.J) (ha : D i = a)
    (h : (V.scale k:ℝ)/V.v ≤ P.X.height i)
    (hh : (P.X.height i:ℝ) < V.q*(V.scale k:ℝ)) :
    i ∈ omitNames P V y D a U r := by
  have he := Plan.mem_expanded h hh
  rw [hc.phase] at he
  apply mem_union_left
  by_cases hx : i ∈ exceptional P y D
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
  apply mem_union_left
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hx⟩,ha⟩,j,hj,
    (mem_filter.mp hm).2,?_⟩,he⟩
  rw [ha]
  have hs : (1-19/20*(V.δ:ℝ))*V.q ≤ 1/(V.v:ℝ) := by
    simpa using Rat.cast_le (K := ℝ) |>.mpr V.relative
  refine (mul_le_mul_of_nonneg_left hc.high.le (by linarith only [V.precise.hi])).trans ?_
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hs (Rat.cast_pos.mpr (V.positive k)).le).trans
  rwa [one_div,inv_mul_eq_div]

theorem ramp_charge (hc : Chosen P V y a r j k)
    (hi : i ∈ P.J) (ha : D i = a) (hu : P.room i ≤ K*V.scale k)
    (h : (P.X.height i:ℝ) < (V.scale k:ℝ)/V.v)
    (hz : (1-(spread:ℝ))*V.scale k ≤ inward P.X y a i + P.X.height i)
    (hh : inward P.X y a i + P.X.height i < V.q*(V.scale k:ℝ)) :
    i ∈ omitNames P V y D a U r := by
  have hw : (V.scale k:ℝ)/V.v ≤ (1-2*(spread:ℝ))*V.scale k := by
    have hs := Rat.cast_le (K := ℝ) |>.mpr (mul_le_mul_of_nonneg_right V.window (V.positive k).le)
    simpa [one_div,inv_mul_eq_div] using hs
  have hs : (0:ℝ) ≤ spread*V.scale k :=
    mul_nonneg (Rat.cast_pos.mpr tp).le (Rat.cast_pos.mpr (V.positive k)).le
  have hy : (spread:ℝ)*V.scale k ≤ inward P.X y a i := by linarith only [hw,h,hz]
  have he := Plan.mem_expanded (V := V) (k := k) (by linarith only [hw,hs,hz]) hh
  rw [hc.phase] at he
  refine mem_union_right _ (mem_filter.mpr ⟨?_,he⟩)
  by_contra hn
  obtain ⟨l,u⟩ := Cutoff.front (y := y) (D := D) hi
    (fun h => hn (mem_union_left _ h)) (fun h => hn (mem_union_right _ h))
  rw [ha] at u
  have hub := Rat.cast_le (K := ℝ) |>.mpr hu
  rw [Rat.cast_mul] at hub
  refine u.not_ge (le_trans ?_ hy)
  apply (mul_le_mul_of_nonneg_left hub (Rat.cast_pos.mpr (unit_pos 4000)).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right unit_bound (Rat.cast_pos.mpr (V.positive k)).le

theorem before_ramp (hy : P.X.Fits P.s y) (hd : Sides P y D)
    (hu : U ⊆ (graph P y D V.δ).left a)
    (he : i ∈ near P V y a U r) (hk : level P V y a U r i = k)
    (hn : i ∉ omitNames P V y D a U r) (hi : i ∈ P.J) (ha : D i = a) :
    inward P.X y a i + P.X.height i < (1-(spread:ℝ))*V.scale k := by
  obtain ⟨j,hj,hm,hc,hb⟩ := assigned hy hu he hk
  have hh := hd.access i (near_sub he) _ hm
  rw [ha] at hh
  have hl := hh.trans_lt hc.high
  have hf := (Tiny.inward_fits hy a).bottom i (sub_near P (near_sub he))
  rcases le_or_gt ((V.scale k:ℝ)/V.v) (P.X.height i:ℝ) with h|h
  · exact False.elim (hn (long_charge hc hm hj hi ha h (by linarith only [hl,hf])))
  exact lt_of_not_ge fun hz => hn (ramp_charge hc hi ha hb h hz hl)

end
end SAP.Quantitative.Price
