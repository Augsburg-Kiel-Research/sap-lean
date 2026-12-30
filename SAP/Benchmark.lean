/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.First

@[expose] public section

/-! Interface between the first geometric comparison and the optimization
of assigned cells with explicit rectangles. The grid and admissibility
tests below are independent of the comparison packing. -/
namespace SAP.Quantitative.Cutoff
open Slit Cells

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)

def side := band k * X.capacity
def limitHeight := D k * X.capacity
def m := columns X.capacity (limitHeight X k) (slit k * X.capacity) (side X k)
def v := width X.capacity (limitHeight X k) (slit k * X.capacity) (side X k)
def q := count X.capacity (limitHeight X k)
def positions (ids : List ι) := menu X (side X k) (v X k) (limitHeight X k) (m X k) (q X k) ids

omit [Fintype ι] [DecidableEq ι] in
theorem counts : q X k = count 1 (D k) ∧ m X k = columns 1 (D k) (slit k) (band k) := by
  have hc := X.cap_pos.ne'
  have e : X.capacity / (D k * X.capacity) = 1 / D k := by
    rw [← div_div, div_right_comm, div_self hc]
  have hq : count X.capacity (limitHeight X k) = count 1 (D k) := by
    unfold limitHeight count
    rw [e]
  refine ⟨hq,?_⟩
  unfold m columns
  rw [hq]
  unfold side
  congr 1
  rw [show (X.capacity-2*(band k*X.capacity)) = (1-2*band k)*X.capacity by ring,
    show slit k*X.capacity-2*(band k*X.capacity) = (slit k-2*band k)*X.capacity by ring,
    ← mul_assoc, mul_div_mul_right _ _ hc]

omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_menu (ids : List ι) :
    (positions X k ids).length ≤ (columns 1 (D k) (slit k) (band k)+1) *
      (ids.length+1)^(count 1 (D k)) := by
  rw [← (counts X k).1,← (counts X k).2]
  exact menu_length _

structure Benchmark (ids : List ι) (a : Answer ι) (x : ι → Fin (m X k) → ℚ) : Prop where
  valid : X.Valid a
  explicit : ∀ i ∈ a.tasks, limitHeight X k ≤ X.height i ∧ a.addr i ∈ positions X k ids
  assignment : Fractional X (fun _ => v X k) η x
  clear : ∀ i c, 0 < x i c → Free X (edge (side X k) (v X k)) (fun _ => v X k) a i c

variable (s : Finset ι)

theorem benchmark (h : Retained X k s) (hs : X.Feasible s) (ids : List ι) (all : ∀ i, i ∈ ids) :
    ∃ a x, Benchmark X k ids a x ∧
      (1-2*e)*(classes X k s).rowA ≤ X.value a.tasks + (1-11*η)*fractionalValue X x := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨p,_,_⟩ := trial k X.cap_pos
  obtain ⟨hh,ht⟩ := hypotheses X k s h
  have sub : (classes X k s).rest ⊆ s := Finset.filter_subset _ _
  obtain ⟨a,x,ha,hgrid,hx,hfree,hv⟩ := first p ids all (hy.restrict sub) hh ht
  let P := classes X k s
  refine ⟨a,x,⟨ha,hgrid,hx,hfree⟩,?_⟩
  change (1-η)*(X.value P.M/2 + (1-e)*X.value P.small) ≤ X.value a.tasks + fractionalValue X x at hv
  change (1-2*e)*(X.value P.M/2 + X.value P.small) ≤ _
  have h₁ : 1-2*e ≤ (1-11*η)*(1-η) := by norm_num [η,e,n]
  have h₂ : 1-2*e ≤ (1-11*η)*(1-η)*(1-e) := by norm_num [η,e,n]
  have l := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-11*η by norm_num [η,e,n])
  apply le_trans _ (le_trans l _)
  · linarith only [mul_le_mul_of_nonneg_right h₁ (X.value_nonneg P.M),
      mul_le_mul_of_nonneg_right h₂ (X.value_nonneg P.small)]
  · rw [mul_add]
    exact add_le_add_left (mul_le_of_le_one_left (X.value_nonneg a.tasks)
      (by linarith only [p.positive])) _

omit [Fintype ι] [DecidableEq ι] in
theorem score_eq (hp : 0 < X.value s) :
    ((classes X k s).mass hp).A * (X.value s:ℝ) = 3*((classes X k s).rowA:ℝ) := by
  let P := classes X k s
  have hq : P.X.value P.I + P.X.value P.J + P.X.value P.S = P.X.value P.small := by
    linarith only [P.near_far,P.split_near]
  have he := congrArg (fun z : ℚ => (z:ℝ)) hq
  simp only [Rat.cast_add] at he
  have hv : (X.value s:ℝ) ≠ 0 := (Rat.cast_pos.mpr hp).ne'
  change (P.mass hp).A * (P.X.value P.s:ℝ) = 3*(P.rowA:ℝ)
  have hv' : (P.X.value P.s:ℝ) ≠ 0 := hv
  simp only [Mass.A,Classes.mass,Classes.rowA,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,
    add_mul,div_right_comm (3 * _ : ℝ) (P.X.value P.s : ℝ) 2,div_mul_cancel₀ _ hv']
  linarith only [he]

/-- If the cell solver handles all admissible comparisons from the finite menu,
it achieves the first score of the quantitative analysis. -/
theorem first_covered (h : Retained X k s) (hs : X.Feasible s) (hp : 0 < X.value s)
    (ids : List ι) (all : ∀ i, i ∈ ids) (outputs : List (Answer ι))
    (solve : ∀ a x, Benchmark X k ids a x → ∃ b ∈ outputs,
      X.value a.tasks + (1-11*η)*fractionalValue X x ≤ X.value b.tasks) :
    Covers X s outputs ((classes X k s).mass hp).A := by
  obtain ⟨a,x,ha,hv⟩ := benchmark X k s h hs ids all
  obtain ⟨b,hb,hb'⟩ := solve a x ha
  have he := hv.trans hb'
  have he' : (1-2*f)*((classes X k s).rowA:ℝ) ≤ X.value b.tasks := by
    rw [← cast_e]
    exact_mod_cast he
  let P := classes X k s
  have hl : P.rowA ≤ X.value s := by
    have le : P.X.value P.rest ≤ P.X.value P.s := P.X.value_mono (Finset.filter_subset _ _)
    change P.rowA ≤ P.X.value P.s
    unfold Classes.rowA
    linarith only [P.med_small,le,P.X.value_nonneg P.M]
  have hl' : ((classes X k s).rowA:ℝ) ≤ X.value s := Rat.cast_le.mpr hl
  have h₁ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ f by norm_num [f])
  have h₂ := mul_nonneg (show 0 ≤ f by norm_num [f]) (Rat.cast_pos (K := ℝ) |>.mpr hp).le
  refine ⟨b,hb,?_⟩
  rw [sub_mul,score_eq X k s hp]
  linarith only [h₁,h₂,he']

end SAP.Quantitative.Cutoff
