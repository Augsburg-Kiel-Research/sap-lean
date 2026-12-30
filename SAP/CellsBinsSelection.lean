/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsWeighted
public import SAP.CellsBinsNumeric

@[expose] public section

/-! Saturation trials and a favorable common shift. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

structure Choice where
  shift : ℕ
  ok : shift ∈ range grid.N
  flag : ℤ → Prop

def Choice.painted (c : Choice) (x : ℝ) := 0 < x ∧ c.flag (grid.bin c.shift x)

variable {ι : Type} [DecidableEq ι] (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool)
    (w : ι → ℝ) (c : Choice)

def ready (z : ℕ) := (J P y D a).filter fun j =>
  grid.phase (grid.rank (P.X.height j)) ≠ z ∧ grid.phase (grid.rank (P.X.height j)+1) ≠ z

def remain := P.H \ (graph P y D fineδ).H

def slackOf (j : ι) := (limit P (graph P y D fineδ).H j : ℝ) - P.X.height j

def nearSlack (z : ℕ) (j : ι) :=
  if 0 < slackOf P y D j then grid.window z (slackOf P y D j) 23 else ∅

def guard (z : ℕ) (i : ι) := grid.window z (101/100 * w i) 2 ∪
  grid.window z (P.residual i) 2

def chosen := (ready P y D a c.shift).filter fun j =>
  c.flag (grid.bin c.shift (P.X.height j)) ∧ ∀ l ∈ nearSlack P y D c.shift j, ¬ c.flag l

def dropS := (T P y D a).filter fun i => c.flag (grid.bin c.shift (inward P.X y (D i) i))

def dropH := (remain P y D).filter fun i => ∃ j ∈ guard P w c.shift i, c.flag j

def gain := wt P (chosen P y D a c) - wt P (dropS P y D a c) - wt P (dropH P y D w c)

theorem shift (hp : 0 < P.X.value P.s) :
    ∃ z ∈ range grid.N, (1-2/2^43)*wt P (J P y D a) ≤ wt P (ready P y D a z) := by
  let k (i : ι) := grid.rank (P.X.height i)
  have miss (r : ℤ) : (∑ z ∈ range grid.N, Sample.ind (grid.phase r = z)) ≤ 1 := by
    by_cases h : grid.phase r ∈ range grid.N
    · rw [sum_eq_single (grid.phase r)]
      · exact (Sample.ind_true rfl).le
      · exact fun _ _ he => Sample.ind_false (Ne.symm he)
      · exact fun e => (e h).elim
    rw [sum_eq_zero (fun z hz => Sample.ind_false (fun he : grid.phase r = z => h (he.symm ▸ hz)))]
    norm_num
  have one (i : ι) :
      (grid.N:ℝ)-2 ≤ ∑ z ∈ range grid.N, Sample.ind
        (grid.phase (k i) ≠ z ∧ grid.phase (k i+1) ≠ z) := by
    have h := sum_le_sum (s := range grid.N) (f := fun z =>
      1-Sample.ind (grid.phase (k i) = z)-Sample.ind (grid.phase (k i+1) = z))
      (g := fun z => Sample.ind (grid.phase (k i) ≠ z ∧ grid.phase (k i+1) ≠ z))
      (fun z _ => by
        by_cases h : grid.phase (k i) = z <;> by_cases he : grid.phase (k i+1) = z <;>
          simp [Sample.ind,h,he])
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
    linarith only [h,miss (k i),miss (k i+1)]
  have avg : ∑ _z ∈ range grid.N, (1-2/2^43)*wt P (J P y D a) ≤
      ∑ z ∈ range grid.N, wt P (ready P y D a z) := by
    rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc,
      show (grid.N:ℝ)*(1-2/2^43) = (grid.N:ℝ)-2 by norm_num [grid_N]]
    simp only [ready,Sample.atoms_filter P,Sample.atoms P]
    rw [sum_comm,mul_comm,sum_mul]
    exact sum_le_sum fun i _ => by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (one i) (Sample.atom_nonneg P hp i)
  exact exists_le_of_sum_le (nonempty_range_iff.mpr grid.n0.ne') avg

theorem cost (hp : 0 < P.X.value P.s) :
    ∃ c : Choice,
      p * ((1-2/2^43-24*p)*wt P (J P y D a) - wt P (T P y D a) -
        6*wt P (remain P y D)) ≤ gain P y D a w c := by
  obtain ⟨z,hz,hf⟩ := shift P y D a hp
  have hs (j : ι) (hj : j ∈ ready P y D a z) :
      grid.bin z (P.X.height j) ∉ nearSlack P y D z j ∧ (nearSlack P y D z j).card ≤ 24 := by
    unfold nearSlack
    split
    next h =>
      have hh := Rat.cast_pos (K := ℝ) |>.mpr (P.X.pos j)
      have lo : slackOf P y D j ≤ 1/2^38*(P.X.height j:ℝ) :=
        Price.slack (mem_filter.mp (mem_filter.mp hj).1).1
      have hb := mul_le_mul lo grid_range.2 (zero_lt_one.trans grid.large).le
        (by positivity)
      exact ⟨grid.outside z _ hh h (by linarith only [hb,hh]),grid.count _ |>.le⟩
    simp
  have ht (i : ι) (_ : i ∈ remain P y D) : (guard P w z i).card ≤ 6 := by
    exact (card_union_le _ _).trans (by rw [grid.count,grid.count])
  obtain ⟨f,h⟩ := Sample.choose P hp (2^46) (ready P y D a z) (T P y D a) (remain P y D)
    (fun j => grid.bin z (P.X.height j)) (fun i => grid.bin z (inward P.X y (D i) i))
    (nearSlack P y D z) (guard P w z) 24 6 hs ht
  refine ⟨⟨z,hz,f⟩,le_trans ?_ h⟩
  have h0 : 0 ≤ wt P (J P y D a) := by
    rw [Sample.atoms P]
    exact sum_nonneg fun i _ => Sample.atom_nonneg P hp i
  norm_num [Sample.price,p] at hf ⊢
  linarith only [h0,hf]

end
end SAP.Quantitative.Saturation
