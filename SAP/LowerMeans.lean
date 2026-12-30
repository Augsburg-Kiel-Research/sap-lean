/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerQuadrature

@[expose] public section

/-! # Propagation of enclosures over a uniform subdivision -/

namespace SAP.Lower.Box
open Finset

theorem hull_holds {a b : Box} {x y z : ℝ} (ha : a.Holds x) (hb : b.Holds z)
    (hl : x ≤ y) (hu : y ≤ z) : (hull a b).Holds y :=
  ⟨ha.1.trans (mul_le_mul_of_nonneg_left hl positive.le),
    (mul_le_mul_of_nonneg_left hu positive.le).trans hb.2⟩

theorem cell_holds {h : Box} {v : ℝ} (hh : h.Holds v) {n : ℕ} (hn : 0 < n)
    (i : ℕ) {x : ℝ} (hl : (i:ℝ)/n ≤ x) (hu : x ≤ ((i:ℝ)+1)/n) :
    (cell h n i).Holds (v*x) := by
  exact hh.mul (hull_holds (rat_holds i n hn) (rat_holds (i+1) n hn) hl (by simpa using hu))

theorem fold_holds (g : ℕ → Box) (y : ℕ → ℝ) (n : ℕ) (hg : ∀ i < n, (g i).Holds (y i)) :
    ((List.range n).foldl (fun a i => a + g i) (ofNat 0)).Holds (∑ i ∈ range n, y i) := by
  induction n with
  | zero => simpa using nat_holds 0
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,sum_range_succ]
    exact (ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))).add (hg n n.lt_succ_self)

/-- The numbers yᵢ can be arbitrary values in the cell enclosures, including
the true mean of the integrand in each cell. -/
theorem quadrature_holds {h : Box} {v : ℝ} (hh : h.Holds v) {n : ℕ} (hn : 0 < n)
    (g : Box → Box) (y : ℕ → ℝ)
    (hg : ∀ i < n, (g (cell h n i)).Holds (y i)) :
    (quadrature n h g).Holds ((∑ i ∈ range n, y i)*v/n) := by
  have hp : 0 < (ofNat n).lo := Nat.mul_pos hn (by norm_num [scale])
  exact ((fold_holds _ _ n hg).mul hh).div (nat_holds n) hp

theorem monotone_holds {a : Box} {x : ℝ} (ha : a.Holds x) {f : ℝ → ℝ} {g : Box → Box}
    (hm : Monotone f) (hg : ∀ i ∈ ({a.lo,a.hi} : Finset ℕ),
      (g (exactGrid i)).Holds (f ((i:ℝ)/scale))) :
    (hull (g (exactGrid a.lo)) (g (exactGrid a.hi))).Holds (f x) := by
  apply hull_holds (hg a.lo (by simp)) (hg a.hi (by simp))
  · exact hm ((div_le_iff₀ positive).mpr (by rw [mul_comm];exact ha.1))
  · exact hm ((le_div_iff₀ positive).mpr (by rw [mul_comm];exact ha.2))

theorem antitone_holds {a : Box} {x : ℝ} (ha : a.Holds x) {f : ℝ → ℝ} {g : Box → Box}
    (hm : Antitone f) (hg : ∀ i ∈ ({a.lo,a.hi} : Finset ℕ),
      (g (exactGrid i)).Holds (f ((i:ℝ)/scale))) :
    (hull (g (exactGrid a.hi)) (g (exactGrid a.lo))).Holds (f x) := by
  apply hull_holds (hg a.hi (by simp)) (hg a.lo (by simp))
  · exact hm ((le_div_iff₀ positive).mpr (by rw [mul_comm];exact ha.2))
  · exact hm ((div_le_iff₀ positive).mpr (by rw [mul_comm];exact ha.1))

end SAP.Lower.Box
