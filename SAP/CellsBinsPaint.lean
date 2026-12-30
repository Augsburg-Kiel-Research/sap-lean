/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsScore

@[expose] public section

/-! Geometric consequences of the three bin tests. The selected trial uses the actual retained tall set. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {w : ι → ℝ} {c : Choice} {j i A : ι}

theorem chosen_J (hj : j ∈ chosen P y D a c) : j ∈ J P y D a :=
  (mem_filter.mp (mem_filter.mp hj).1).1

theorem colored (hj : j ∈ chosen P y D a c) {x : ℝ} (hl : (P.X.height j:ℝ) ≤ grid.q*x)
    (hu : x ≤ grid.q*P.X.height j) : c.painted x := by
  obtain ⟨hr,hk,_⟩ := mem_filter.mp hj
  obtain ⟨_,hm,hp⟩ := mem_filter.mp hr
  have hh := P.X.height_pos j
  have hx := pos_of_mul_pos_right (hh.trans_le hl) grid.qp.le
  obtain ⟨hb,ht⟩ := grid.interior hh c.ok hm hp
  have he := (mul_le_mul_iff_right₀ grid.qp).mp (hb.trans hl)
  have he' := hu.trans_lt ht
  obtain ⟨h0,h1⟩ := grid.bracket c.shift hx
  rw [Mesh.base,←Mesh.next] at he' h1
  have hv := (grid.strict c.shift).lt_iff_lt.mp (h0.trans_lt he')
  have hv' := (grid.strict c.shift).lt_iff_lt.mp (he.trans_lt h1)
  have heq : grid.bin c.shift x = grid.bin c.shift (P.X.height j) := by omega
  exact ⟨hx,by rwa [heq]⟩

theorem height_colored (hj : j ∈ chosen P y D a c) : c.painted (P.X.height j) := by
  have hh := le_mul_of_one_le_left (P.X.height_pos j).le grid.q1.le
  exact colored hj hh hh

theorem excluded (hj : j ∈ chosen P y D a c) {x : ℝ} (hc : c.painted x)
    (hu : x ≤ slackOf P y D j) : x < ρ * slackOf P y D j := by
  by_contra! h
  have hs := hc.1.trans_le hu
  have hx : slackOf P y D j ≤ x*grid.V^23 := by
    refine le_trans (le_mul_of_one_le_right hs.le grid_cover) ?_
    rw [←mul_assoc,mul_comm (slackOf P y D j)]
    exact mul_le_mul_of_nonneg_right h (pow_pos (zero_lt_one.trans grid.large) _).le
  apply (mem_filter.mp hj).2.2 _ _ hc.2
  rw [nearSlack,ite_eq_left hs]
  exact grid.inside _ _ hc.1 hu hx

theorem no_guard (hA : A ∈ H P y D w c) (he : A ∉ (graph P y D fineδ).H)
    {x : ℝ} (hc : c.painted x) : grid.bin c.shift x ∉ guard P w c.shift A := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hA
  exact fun ha => h' (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,he⟩,_,ha,hc.2⟩)

theorem no_width (hA : A ∈ H P y D w c) (he : A ∉ (graph P y D fineδ).H)
    {x : ℝ} (hc : c.painted x) (hu : x ≤ 101/100*w A) : x < 99/100*w A := by
  by_contra! h
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) grid_range.1 2) hc.1.le
  exact no_guard hA he hc (mem_union_left _ (grid.inside _ _ hc.1 hu
    (by linarith only [ht,h,hc.1])))

theorem surviving (hi : i ∈ S P y D a c) :
    i ∈ P.S ∧ i ∈ P.near ∧ i ∈ P.s ∧
    (2:ℝ)^1600 * P.X.height i < inward P.X y (D i) i + P.X.height i := by
  obtain ⟨hs,hp⟩ := mem_sdiff.mp (mem_sdiff.mp hi).1
  have hn := (mem_filter.mp hs).1
  exact ⟨hs,hn,Position.sub_near P hn,lt_of_not_ge fun h => hp (mem_filter.mpr ⟨hs,h⟩)⟩

theorem outside_color (hd : Position.Sides P y D) (hi : i ∈ S P y D a c) (ha : D i = a)
    (hc : c.painted (inward P.X y (D i) i)) (hA : A ∈ live P (H P y D w c) i) :
    (1+1/2^37)*inward P.X y (D i) i < P.residual A := by
  by_contra! h
  obtain ⟨h0,h1⟩ := mem_sdiff.mp hi
  have hv := (Rat.cast_le (K := ℝ) |>.mpr (Price.upper hA)).trans h
  suffices hh : i ∈ T P y D a from h1 (mem_filter.mpr ⟨hh,hc.2⟩)
  apply (forced (subH P y D w c) h0 ha ⟨A,hA⟩ hv _).1
  intro B hB e
  by_contra he
  apply no_guard (mem_inter.mp hB).2 he hc
  apply mem_union_right
  have hB' : inward P.X y (D i) i ≤ P.residual B := by
    exact (le_add_of_nonneg_right (P.X.height_pos i).le).trans ((hd.range i
      (surviving hi).2.1).trans (Rat.cast_le.mpr (P.minimum (mem_inter.mp hB).1)))
  apply grid.inside _ _ hc.1 hB'
  rw [e]
  exact hv.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) grid_range.1 _)) hc.1.le)

end
end SAP.Quantitative.Saturation
