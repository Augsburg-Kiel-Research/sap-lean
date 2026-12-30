/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Central

@[expose] public section

/-! The first comparison. This result is independent of the order used
to sweep the input. The output comprises explicit placements from a fixed
polynomial list, with an integral witness for the cells they leave free. -/
namespace SAP.Slit
open Finset Cells
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    {s : Finset ι} {y : ι → ℝ} {η d v r w : ℚ} {m q n : ℕ}

structure Trial (C η d v r w : ℚ) (m q n : ℕ) : Prop where
  positive : 0 < η
  small : η ≤ 1/32
  medium : 0 < d
  width : 0 < v
  margin : 0 ≤ r
  slit : 0 < w
  narrow : w < d
  cells : 0 < m
  choices : 0 < n
  fill : 2*r + m*v = C
  count : C ≤ q*d
  slack : 2*r + (2*q+1)*v ≤ w
  bands : 4*n*w ≤ C

omit [Fintype ι] [DecidableEq ι] in
theorem value_split (X : Instance ι) (d : ℚ) (s : Finset ι) :
    X.value (med X d s) + X.value (tiny X d s) = X.value s :=
  sum_filter_add_sum_filter_not s _ _

omit [Fintype ι] [DecidableEq ι] in
theorem shares (hw : w < d) (hs : ∀ i ∈ tiny X d s, X.height i ≤ w) :
    X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s) ≤
      ∑ i ∈ s, share X n w i := by
  rw [Instance.value,Instance.value,med,tiny,sum_filter,sum_filter,div_eq_mul_inv,sum_mul,mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : d ≤ X.height i
  · simp only [h,ite_true,not_true_eq_false,ite_false,mul_zero,add_zero,share]
    rw [ite_eq_right (not_le.mpr (Rat.cast_lt.mpr (hw.trans_le h))),div_eq_mul_inv]
  · have hh : (X.height i:ℝ) ≤ w := Rat.cast_le.mpr (hs i (mem_filter.mpr ⟨hi,h⟩))
    simp [h,share,hh]

theorem first (p : Trial X.capacity η d v r w m q n) (ids : List ι) (all : ∀ i, i ∈ ids)
    (hy : X.Fits s y) (hh : ∀ i ∈ s, X.height i ≤ X.capacity - 4*n*w)
    (ht : ∀ i ∈ tiny X d s, X.height i ≤ w ∧ X.height i ≤ delta η*v) :
    ∃ (a : Answer ι) (x : ι → Fin m → ℚ), X.Valid a ∧
      (∀ j ∈ a.tasks, d ≤ X.height j ∧ a.addr j ∈ menu X r v d m q ids) ∧
      Fractional X (fun _ => v) η x ∧
      (∀ i c, 0 < x i c → Free X (edge r v) (fun _ => v) a i c) ∧
      (1-η)*(X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s)) ≤
        X.value a.tasks + fractionalValue X x := by
  obtain ⟨t,z,sub,hz,top,gain⟩ := good_slit hy (Rat.cast_pos.mpr p.slit) p.choices
    (by exact_mod_cast p.bands) (by intro i hi; exact_mod_cast hh i hi)
  have hc : Central X t (shift X z d v r) r v d := by
    obtain ⟨ha,hb,hc⟩ := clearance hz top (Rat.cast_pos.mpr p.medium)
      (Rat.cast_nonneg.mpr p.width.le) (Rat.cast_nonneg.mpr p.margin)
      (q := q) (by exact_mod_cast p.count) (by exact_mod_cast p.slack)
    exact ⟨ha,hb,hc⟩
  have small : tiny X d t ⊆ tiny X d s := filter_subset_filter _ sub
  obtain ⟨a,x,ha,hm,hg,hf,free,val⟩ := hc.comparison ids all p.medium p.count p.margin
    p.width p.cells p.fill p.positive p.small (fun i hi => (ht _ (small hi)).2)
  refine ⟨a,x,ha,fun j hj => ⟨(mem_filter.mp (hm ▸ hj : j ∈ med X d t)).2,hg j hj⟩,
    hf,free,?_⟩
  have total := (shares (n := n) p.narrow (fun i hi => (ht i hi).1)).trans gain
  rw [hm,val]
  have e := mul_le_mul_of_nonneg_left total (show 0 ≤ 1-η by linarith [p.small])
  rw [← value_split X d t] at e
  linarith only [e,mul_nonneg p.positive.le (X.value_nonneg (med X d t))]

theorem first_packing (p : Trial X.capacity η d v r w m q n) (ids : List ι)
    (all : ∀ i, i ∈ ids) (hy : X.Fits s y) (hh : ∀ i ∈ s, X.height i ≤ X.capacity - 4*n*w)
    (ht : ∀ i ∈ tiny X d s, X.height i ≤ w ∧ X.height i ≤ delta η*v) :
    ∃ b : Answer ι, X.Valid b ∧
      (1-10*η)*(X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s)) ≤ X.value b.tasks := by
  obtain ⟨a,x,ha,_,hf,free,hv⟩ := first p ids all hy hh ht
  obtain ⟨hlo,htop,hsep⟩ := edges p.margin p.width p.fill
  obtain ⟨b,hb,_,hvb⟩ := hf.with_explicit p.positive p.small hlo htop hsep ha free
  refine ⟨b,hb,le_trans ?_ hvb⟩
  let V := X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s)
  have hn : (1:ℚ) ≤ n := by exact_mod_cast p.choices
  have hs : 0 ≤ 1 - 1/(n:ℚ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0:ℚ)<1) hn |>.trans (by norm_num))
  have hV : 0 ≤ V := add_nonneg (div_nonneg (X.value_nonneg _) (by norm_num))
    (mul_nonneg hs (X.value_nonneg _))
  have e := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-9*η by linarith [p.small])
  change (1-10*η)*V ≤ _
  change (1-9*η)*((1-η)*V) ≤ _ at e
  linarith only [e,mul_nonneg (sq_nonneg η) hV,mul_nonneg p.positive.le (X.value_nonneg a.tasks)]

end SAP.Slit
