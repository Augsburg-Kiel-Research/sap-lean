/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Alternating exponential bounds via the mean value theorem -/

namespace SAP.Lower.Box
open Set
noncomputable section

def expPoly (n : ℕ) (x : ℝ) := partialSum 1 x (fun _ => 1) n

theorem expPoly_succ (n : ℕ) (x : ℝ) :
    expPoly (n+1) x = if (n+1)%2=1 then expPoly n x - magnitude 1 x (n+1)
      else expPoly n x + magnitude 1 x (n+1) := by
  simp [expPoly,partialSum,term]

theorem magnitude_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => magnitude 1 y (n+1)) (magnitude 1 x n) x := by
  induction n with
  | zero => simpa [magnitude] using hasDerivAt_id' x
  | succ n ih =>
    have he := (ih.mul (hasDerivAt_id' x)).div_const ((n:ℝ)+1+1)
    simp only [Pi.mul_apply] at he
    rw [show (fun y => magnitude 1 y (n+1+1)) =
      (fun y => magnitude 1 y (n+1)*y/((n:ℝ)+1+1)) by ext;rw [magnitude,Nat.cast_succ]]
    refine he.congr_deriv ?_
    rw [magnitude]
    field_simp

theorem expPoly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (expPoly (n+1)) (-expPoly n x) x := by
  induction n with
  | zero =>
    have he := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)
    rw [show expPoly (0+1) = fun y => 1-y by ext;simp [expPoly,partialSum,term,magnitude]]
    exact he.congr_deriv (by rw [zero_sub];rfl)
  | succ n ih =>
    rw [show expPoly (n+1+1) = fun y =>
      if (n+1+1)%2=1 then expPoly (n+1) y - magnitude 1 y (n+1+1)
      else expPoly (n+1) y + magnitude 1 y (n+1+1) from funext (expPoly_succ _),
      expPoly_succ n x]
    by_cases h : (n+1+1)%2 = 1
    · simp only [h,ite_true,ite_eq_right (by omega : ¬(n+1)%2=1)]
      exact (ih.sub (magnitude_deriv _ x)).congr_deriv (by ring)
    · simp only [ite_eq_right h,ite_eq_left (by omega : (n+1)%2=1)]
      exact (ih.add (magnitude_deriv _ x)).congr_deriv (by ring)

theorem scalar_compare (f d : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (d x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ d x) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x := by
  rcases hx.eq_or_lt with he|he
  · rw [he]
  obtain ⟨y,hy,hh⟩ := exists_hasDerivAt_eq_slope f d he
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  linarith [(eq_div_iff (sub_pos.mpr he).ne').mp hh,mul_nonneg (h y hy.1.le) he.le]

theorem expPoly_zero (n : ℕ) : expPoly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [expPoly_succ,ih,magnitude]

theorem exp_enclosed (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (n%2 = 0 → Real.exp (-x) ≤ expPoly n x) ∧
    (n%2 = 1 → expPoly n x ≤ Real.exp (-x)) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => Real.exp_le_one_iff.mpr (by linarith),by omega⟩
  | succ n ih =>
    have he : ∀ y, HasDerivAt (fun a => Real.exp (-a)) (-Real.exp (-y)) y := fun y =>
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id' y).neg).congr_deriv (by ring)
    constructor
    · intro hn
      have hh := scalar_compare _ _ (fun y => (expPoly_deriv n y).sub (he y))
        (fun y hy => by linarith [(ih y hy).2 (by omega)]) x hx
      simpa [expPoly_zero] using hh
    · intro hn
      have hh := scalar_compare _ _ (fun y => (he y).sub (expPoly_deriv n y))
        (fun y hy => by linarith [(ih y hy).1 (by omega)]) x hx
      simpa [expPoly_zero] using hh

theorem grid_holds (i : ℕ) : (exactGrid i).Holds ((i:ℝ)/scale) := by
  have hp := positive
  have he : (scale:ℝ)*((i:ℝ)/scale) = i := by field_simp
  exact ⟨he.ge,he.le⟩

theorem expAt_holds {a : Box} {x : ℝ} (ha : a.Holds x) (hx : x ≤ 1) :
    (expAt a).Holds (Real.exp (-x)) := by
  have hu : (ofNat 1).Holds 1 := by simpa using nat_holds 1
  exact series_holds hu ha hx (fun _ _ _ => le_rfl) rfl 8 (by decide)
    ⟨(exp_enclosed 15 _ ha.nonneg).2 rfl,(exp_enclosed 16 _ ha.nonneg).1 rfl⟩

theorem expNeg_holds {a : Box} {x : ℝ} (ha : a.Holds x) (hu : a.hi ≤ scale) :
    (expNeg a).Holds (Real.exp (-x)) := by
  refine antitone_holds (g := expAt) ha
    (f := fun z => Real.exp (-z)) (fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg h)) ?_
  intro i hi
  refine expAt_holds (grid_holds i) ((div_le_one positive).mpr ?_)
  have ha' : a.lo ≤ a.hi := by exact_mod_cast ha.1.trans ha.2
  simp at hi
  rcases hi with rfl|rfl <;> exact_mod_cast (by omega : _ ≤ scale)

end
end SAP.Lower.Box
