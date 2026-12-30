/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerBudget

@[expose] public section

/-! # The bound for a missing anchor or complement, applied to the gadget itself -/

namespace SAP.Lower.Gadget
open Finset

variable {n m P : ℕ} (G : Gadget n m P) {s : Finset (Job n m P)} {y : Job n m P → ℝ}

/-- Count rounded height at the two slots together. The anchors use their
full height at both slots. Ordinary tasks and early selectors are counted
only at the slot used to bound their contribution. -/
def units : Job n m P → ℕ
  | .upper | .lower => 2*(100*n^2)
  | .g _ | .h _ | .a _ | .reward _ _ => 1
  | .early _ => G.D
  | _ => 0

def err : Job n m P → ℚ
  | .a _ => 3*n*delta n
  | _ => 0

def spent (k : ℕ) (j : Job n m P) : ℚ :=
  if start j ≤ k ∧ k < G.stop j then G.height j else 0

theorem spent_bound (h : G.raw.Fits s y) (k : ℕ) :
    (∑ j ∈ s, G.spent k j) ≤ capacity n (Icc 1 n) := by
  unfold spent
  rw [← sum_filter]
  refine slot_volume (time := k) (bottom := 0) h (filter_subset _ _) ?_ G.cap_positive.le
    (fun i hi => h.bottom i (mem_filter.mp hi).1) ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := (mem_filter.mp hj).2
    exact ⟨Nat.cast_le.mpr hl,Nat.cast_lt.mpr hu⟩
  · intro j hj
    rw [zero_add]
    exact h.top j (mem_filter.mp hj).1

theorem spent_nonneg (k : ℕ) (j : Job n m P) : 0 ≤ G.spent k j := by
  unfold spent
  split
  · exact (G.widths_positive j).le
  · exact le_rfl

theorem spent_eq {k : ℕ} {j : Job n m P} (hl : start j ≤ k) (hu : k < G.stop j) :
    G.spent k j = G.height j := ite_eq_left ⟨hl,hu⟩

theorem units_bound (j : Job n m P) :
    (G.units j : ℚ) ≤ G.spent (2*n) j + G.spent (3*n+m) j + err j := by
  have hn := G.positive
  have hm := G.four
  obtain ⟨_,_,hz,_,hp,_⟩ := widths hn
  have h₀ := G.spent_nonneg (2*n) j
  have hR := G.spent_nonneg (3*n+m) j
  cases j with
  | upper | lower =>
      rw [G.spent_eq (by simp only [start]; omega) (by simp only [stop]; omega),
        G.spent_eq (by simp only [start]; omega) (by simp only [stop]; omega)]
      simp only [units,height,anchor,err]
      push_cast
      linarith
  | g i | h i =>
      rw [G.spent_eq (by simp only [start]; omega) (by simp only [stop]; omega)]
      simp only [units, height, initial, err, Nat.cast_one]
      linarith [show 0 ≤ ((i.val+1 : ℕ) : ℚ)*delta n by positivity]
  | a i =>
      rw [G.spent_eq (k := 3*n+m) (by simp only [start]; omega) (by simp only [stop]; omega)]
      simp only [units,height,err,Nat.cast_one]
      have hr := G.last (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
      linarith [replacement_shortfall hn (hr.trans (by omega))]
  | reward k i =>
      rw [G.spent_eq (k := 3*n+m) (by simp only [start]; omega) (by simp only [stop]; omega)]
      simp only [units,height,err,Nat.cast_one,payHeight,base]
      linarith [show 0 ≤ ((k.val+1 : ℕ) : ℚ)*zeta n by positivity,
        show 0 ≤ 2*(n : ℚ)*delta n by positivity]
  | early i =>
      rw [G.spent_eq (k := 3*n+m) (by simp only [start]; omega) (by simp only [stop]; omega)]
      simp only [units,height,err]
      linarith
  | _ => simp only [units,err,Nat.cast_zero]; linarith

theorem round_two_slots (h : G.raw.Fits s y) :
    s.sum G.units ≤ 4*n+4*(100*n^2) := by
  have hslots := sum_le_sum (s := s) (fun j _ => G.units_bound j)
  rw [← Nat.cast_sum,sum_add_distrib,sum_add_distrib] at hslots
  obtain ⟨_,he,hz,hz',hd,hd'⟩ := widths G.positive
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast G.positive
  have hu := mul_le_mul_of_nonneg_right hn hz.le
  have hu' := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ (n : ℚ)^2 by nlinarith) hd.le
  have herr : s.sum err ≤ 3*(n : ℚ)^2*delta n := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans (le_of_eq ?_)
    · intro j _ _
      cases j <;> simp only [err] <;> positivity
    · rw [sum_jobs]
      simp [err]
      ring
  have hwidth := (gap_width_bound (cells := Icc 1 n) G.positive
    (by rw [Nat.card_Icc]; omega) (fun _ hi => (mem_Icc.mp hi).2)).2
  rw [show (Icc 1 n).card = n by rw [Nat.card_Icc]; omega] at hwidth
  have h₀ := G.spent_bound h (2*n)
  have hR := G.spent_bound h (3*n+m)
  unfold capacity at h₀ hR
  by_contra! hbad
  have hlow : (4 : ℚ)*n+4*(100*(n : ℚ)^2)+1 ≤ ↑(s.sum G.units) := by exact_mod_cast hbad
  linarith

def surplus (j : Job n m P) : ℚ := G.profit j-G.units j

theorem surplus_nonneg {j : Job n m P} (hu : j ≠ .upper) (hl : j ≠ .lower) :
    0 ≤ G.surplus j := by
  obtain ⟨_,hv,_,hlate⟩ := positive_profits G.positive G.large
  cases j <;> simp only [surplus,profit,units,Nat.cast_zero,Nat.cast_one] <;>
    first | contradiction | linarith

theorem surplus_total :
    ∑ j, G.surplus j =
      2*u*n+3+2*v*n + 3*((n : ℚ)-1)+slope*p*n-2*P-4*anchor n := by
  rw [sum_jobs]
  have h₁ : ((n-1 : ℕ) : ℚ) = n-1 := by rw [Nat.cast_sub G.positive,Nat.cast_one]
  simp only [surplus,units,profit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h₁,anchor]
  push_cast
  linarith [congrArg (fun x : ℚ => slope*x) G.pd]

theorem missing_complement_bound (h : G.raw.Fits s y)
    (hu : Job.upper ∈ s) (hl : Job.lower ∈ s)
    (hc : Job.upperComplement ∉ s ∨ Job.lowerComplement ∉ s) :
    G.raw.value s ≤ (b+f)*n := by
  have hloss (j : Job n m P) (hj : j ∉ s) : G.surplus j ≤ (univ \ s).sum G.surplus := by
    refine single_le_sum ?_ (mem_sdiff.mpr ⟨mem_univ _,hj⟩)
    intro k hk
    have hne := (mem_sdiff.mp hk).2
    exact G.surplus_nonneg (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have hc' : v*n ≤ (univ \ s).sum G.surplus := by
    rcases hc with h'|h'
    · simpa [surplus,profit,units] using hloss .upperComplement h'
    · simpa [surplus,profit,units] using hloss .lowerComplement h'
  have he := sum_sdiff (f := G.surplus) (subset_univ s)
  rw [G.surplus_total] at he
  have hx : s.sum G.surplus = G.raw.value s - (↑(s.sum G.units) : ℚ) := by
    unfold surplus
    rw [sum_sub_distrib,Nat.cast_sum]
    rfl
  have hr : (↑(s.sum G.units) : ℚ) ≤ 4*n+4*anchor n := by
    unfold anchor
    exact_mod_cast G.round_two_slots h
  unfold b v
  unfold v at he hc'
  linarith [show (0 : ℚ) ≤ P by positivity]

theorem missing_end_bound (h : G.raw.Fits s y)
    (hj : ¬ (Job.upper ∈ s ∧ Job.lower ∈ s ∧ Job.upperComplement ∈ s ∧ Job.lowerComplement ∈ s)) :
    G.raw.value s ≤ (b+f)*n := by
  by_cases ha : Job.upper ∈ s ∧ Job.lower ∈ s
  · exact G.missing_complement_bound h ha.1 ha.2 (by tauto)
  exact missing_anchor (by positivity) (G.missing_anchor_bound (by tauto))

end SAP.Lower.Gadget
