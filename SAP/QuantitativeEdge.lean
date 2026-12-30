/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Benchmark

@[expose] public section

/-!
# The extra survival probability of interior medium tasks

A task separated from each edge by the width of the slit band survives
both slits. The same strip menu therefore pays for its full profit, giving
an extra half of its profit compared with the first score.
-/
noncomputable section
namespace SAP.Quantitative.Rows

open Finset Slit Cells

variable {ι : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ}
    {η d v r w : ℚ} {m q n : ℕ}

def Interior (X : Instance ι) (y : ι → ℝ) (u : ℝ) (i : ι) : Prop :=
  u ≤ y i ∧ y i + X.height i ≤ X.capacity - u

instance (X : Instance ι) (y : ι → ℝ) (u : ℝ) (i : ι) :
    Decidable (Interior X y u i) := by unfold Interior; infer_instance

def interior (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (d : ℚ) (u : ℝ) :=
  (med X d s).filter (Interior X y u)

theorem inside_survival {i : ι} {u : ℝ}
    (hw : 0 < w) (hwd : w < d) (hu : 2*n*(w:ℝ) ≤ u)
    (hi : i ∈ interior X s y d u) :
    (2*n:ℚ)*(share X n w i + X.profit i/2) ≤
      ∑ k ∈ range n, (earned X y w (low w k) i + earned X y w (high X.capacity w k) i) := by
  obtain ⟨hm,hl,hr⟩ := mem_filter.mp hi
  have hh : ¬ (X.height i:ℝ) ≤ w := not_le.mpr
    (Rat.cast_lt.mpr (hwd.trans_le (mem_filter.mp hm).2))
  rw [share,ite_eq_right hh]
  have he : (2*n:ℚ)*(X.profit i/2+X.profit i/2) =
      ∑ _k ∈ range n, (X.profit i + X.profit i) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    ring
  rw [he]
  apply sum_le_sum
  intro k hk
  have h := (band (Rat.cast_pos.mpr hw) hk).2.trans hu
  have hx : Safe X y w (low w k) i := Or.inr (h.trans hl)
  have hz : Safe X y w (high X.capacity w k) i := Or.inl (by unfold high; linarith)
  simp [earned,hx,hz]

theorem better_slit (p : Trial X.capacity η d v r w m q n)
    (hy : X.Fits s y) (hh : ∀ i ∈ s, X.height i ≤ X.capacity - 4*n*w)
    (ht : ∀ i ∈ tiny X d s, X.height i ≤ w)
    {u : ℝ} (hu : 2*n*(w:ℝ) ≤ u) :
    ∃ (t : Finset ι) (z : ι → ℝ), t ⊆ s ∧ X.Fits t z ∧
      (∀ i ∈ t, z i + X.height i ≤ X.capacity - (w:ℝ)) ∧
      X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s) +
        X.value (interior X s y d u)/2 ≤ X.value t := by
  classical
  let core := interior X s y d u
  let V := (∑ i ∈ s, share X n w i) + X.value core / 2
  let P (l : ℝ) := X.value (keep X s y w l)
  have he (l : ℝ) : P l = ∑ i ∈ s, earned X y w l i := by
    simp only [P,Instance.value,keep,sum_filter,earned]
  have hw := Rat.cast_pos (K := ℝ) |>.mpr p.slit
  have hc : 4*n*(w:ℝ) ≤ X.capacity := by exact_mod_cast p.bands
  have sub : core ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
  have ve : V = ∑ i ∈ s, (share X n w i + if i ∈ core then X.profit i/2 else 0) := by
    have hc' : s.filter (· ∈ core) = core := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
    rw [sum_add_distrib,← sum_filter,hc']
    simp only [V, Instance.value, div_eq_mul_inv, sum_mul]
  have avg : ∑ _k ∈ range n, 2*V ≤
      ∑ k ∈ range n, (P (low w k) + P (high X.capacity w k)) := by
    simp only [he,← sum_add_distrib]
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_comm (n : ℚ) 2,
      sum_comm,ve,mul_sum]
    apply sum_le_sum
    intro i hi
    split
    next hi' => exact inside_survival p.slit p.narrow hu hi'
    next =>
      rw [add_zero]
      exact survival hw p.choices (by exact_mod_cast hh i hi)
  obtain ⟨k,hk,hp⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr p.choices.ne') avg
  obtain ⟨hl,hu'⟩ := band hw hk
  have use (l : ℝ) (h₁ : 0 ≤ l) (h₂ : l+w ≤ X.capacity) (h₃ : V ≤ P l) :
      ∃ (t : Finset ι) (z : ι → ℝ), t ⊆ s ∧ X.Fits t z ∧
        (∀ i ∈ t, z i + X.height i ≤ X.capacity - (w:ℝ)) ∧
        X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s) +
          X.value core/2 ≤ X.value t := by
    obtain ⟨hfit,htop⟩ := closed hy hw.le h₁ h₂
    exact ⟨_,_,filter_subset _ _,hfit,htop,
      (add_le_add_left (shares (n := n) p.narrow ht) _).trans h₃⟩
  by_cases h : V ≤ P (low w k)
  · exact use _ hl (by linarith) h
  · exact use (high X.capacity w k) (by unfold high; linarith)
      (by unfold high; linarith) (by linarith)

theorem bonus_first [Fintype ι] [DecidableEq ι] (p : Trial X.capacity η d v r w m q n)
    (ids : List ι) (all : ∀ i, i ∈ ids)
    (hy : X.Fits s y) (hh : ∀ i ∈ s, X.height i ≤ X.capacity - 4*n*w)
    (ht : ∀ i ∈ tiny X d s, X.height i ≤ w ∧ X.height i ≤ Cells.delta η*v)
    {u : ℝ} (hu : 2*n*(w:ℝ) ≤ u) :
    ∃ (a : Answer ι) (x : ι → Fin m → ℚ), X.Valid a ∧
      (∀ j ∈ a.tasks, d ≤ X.height j ∧ a.addr j ∈ menu X r v d m q ids) ∧
      Fractional X (fun _ => v) η x ∧
      (∀ i c, 0 < x i c → Free X (edge r v) (fun _ => v) a i c) ∧
      (1-η)*(X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s) +
        X.value (interior X s y d u)/2) ≤ X.value a.tasks + fractionalValue X x := by
  obtain ⟨t,z,sub,hz,top,gain⟩ := better_slit p hy hh (fun i hi => (ht i hi).1) hu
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
  rw [hm,val]
  have e := mul_le_mul_of_nonneg_left gain (show 0 ≤ 1-η by linarith [p.small])
  rw [← value_split X d t] at e
  linarith only [e,mul_nonneg p.positive.le (X.value_nonneg (med X d t))]

end SAP.Quantitative.Rows

namespace SAP.Quantitative.Cutoff
open Finset Slit Cells Rows
variable {ι : Type} (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)

def edgeWidth : ℝ := ((D k * X.capacity : ℚ):ℝ)/100

def inside : Finset ι := interior X (classes X k s).rest y (D k*X.capacity) (edgeWidth X k)

theorem inside_med : inside X k s y ⊆ (classes X k s).M := filter_subset _ _

theorem band_le : 2*n*((slit k * X.capacity:ℚ):ℝ) ≤ edgeWidth X k := by
  have he : (n:ℚ)*e = 1 := by norm_num [e,n]
  have h : 2*n*(slit k*X.capacity) ≤ D k*X.capacity/100 := by
    unfold slit
    linarith only [congrArg (· * (D k * X.capacity)) he,mul_pos (pos k) X.cap_pos]
  unfold edgeWidth
  exact_mod_cast h

variable [Fintype ι] [DecidableEq ι]

theorem bonus_benchmark (h : Retained X k s) (hy : X.Fits s y)
    (ids : List ι) (all : ∀ i, i ∈ ids) :
    ∃ a x, Benchmark X k ids a x ∧
      (1-2*e)*((classes X k s).rowA + X.value (inside X k s y)/2) ≤
        X.value a.tasks + (1-11*η)*fractionalValue X x := by
  obtain ⟨p,_,_⟩ := trial k X.cap_pos
  obtain ⟨hh,ht⟩ := hypotheses X k s h
  have sub : (classes X k s).rest ⊆ s := Finset.filter_subset _ _
  obtain ⟨a,x,ha,hgrid,hx,hfree,hv⟩ :=
    bonus_first p ids all (hy.restrict sub) hh ht (band_le X k)
  let P := classes X k s
  refine ⟨a,x,⟨ha,hgrid,hx,hfree⟩,?_⟩
  change (1-η)*(X.value P.M/2 + (1-e)*X.value P.small + X.value (inside X k s y)/2)
    ≤ X.value a.tasks + fractionalValue X x at hv
  change (1-2*e)*(X.value P.M/2 + X.value P.small + X.value (inside X k s y)/2) ≤ _
  have h₁ : 1-2*e ≤ (1-11*η)*(1-η) := by norm_num [η,e,n]
  have h₂ : 1-2*e ≤ (1-11*η)*(1-η)*(1-e) := by norm_num [η,e,n]
  have l := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-11*η by norm_num [η,e,n])
  apply le_trans _ (le_trans l _)
  · linarith only [mul_le_mul_of_nonneg_right h₁ (X.value_nonneg P.M),
      mul_le_mul_of_nonneg_right h₁ (X.value_nonneg (inside X k s y)),
      mul_le_mul_of_nonneg_right h₂ (X.value_nonneg P.small)]
  · rw [mul_add]
    exact add_le_add_left (mul_le_of_le_one_left (X.value_nonneg a.tasks)
      (by linarith only [p.positive])) _

def bonus : ℝ := 3 * (X.value (inside X k s y):ℝ) / X.value s

theorem bonus_covered (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (all : ∀ i, i ∈ ids) (outputs : List (Answer ι))
    (solve : ∀ a x, Benchmark X k ids a x → ∃ b ∈ outputs,
      X.value a.tasks + (1-11*η)*fractionalValue X x ≤ X.value b.tasks) :
    Covers X s outputs (((classes X k s).mass hp).A + bonus X k s y/2) := by
  obtain ⟨a,x,ha,hv⟩ := bonus_benchmark X k s y h hy ids all
  obtain ⟨z,hz,hz'⟩ := solve a x ha
  have he := hv.trans hz'
  have he' : (1-2*f)*(((classes X k s).rowA:ℝ) + (X.value (inside X k s y):ℝ)/2) ≤
      X.value z.tasks := by
    rw [← cast_e]
    exact_mod_cast he
  let P := classes X k s
  have hl : P.rowA + X.value (inside X k s y)/2 ≤ X.value s := by
    have le : P.X.value P.rest ≤ P.X.value P.s := P.X.value_mono (Finset.filter_subset _ _)
    have hmed : P.X.value (inside X k s y) ≤ P.X.value P.M := X.value_mono (inside_med X k s y)
    change P.rowA + P.X.value (inside X k s y)/2 ≤ P.X.value P.s
    unfold Classes.rowA
    linarith only [P.med_small,le,hmed]
  have hl' : ((classes X k s).rowA:ℝ) + (X.value (inside X k s y):ℝ)/2 ≤ X.value s := by
    exact_mod_cast hl
  have h₁ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ f by norm_num [f])
  have hv' : (0:ℝ) < X.value s := Rat.cast_pos.mpr hp
  have h₂ := mul_nonneg (show 0 ≤ f by norm_num [f]) hv'.le
  refine ⟨z,hz,?_⟩
  rw [sub_mul,add_mul,score_eq X k s hp,bonus,
    div_mul_eq_mul_div,div_mul_cancel₀ _ hv'.ne']
  linarith only [h₁,h₂,he']

/-- The extra half-share bounds the profit deleted from the medium tasks.
Profit is measured in units in which the full comparison is worth three. -/
theorem inside_loss (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (all : ∀ i, i ∈ ids) (outputs : List (Answer ι))
    (solve : ∀ a x, Benchmark X k ids a x → ∃ z ∈ outputs,
      X.value a.tasks + (1-11*η)*fractionalValue X x ≤ X.value z.tasks)
    (hn : ((classes X k s).mass hp).Near)
    (low : ∀ a, Covers X s outputs a → a ≤ 2+b) :
    bonus X k s y ≤ 6*b := by
  have hbonus := low _ (bonus_covered X k s y h hy hp ids all outputs solve)
  linarith only [hn.a_low,hbonus]

end SAP.Quantitative.Cutoff
