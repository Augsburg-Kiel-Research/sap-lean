/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerExp

@[expose] public section

/-! # Alternating bounds for the normal integral -/

namespace SAP.Lower.Box
noncomputable section

def oddDivisor (k : ℕ) := 2*k+1
def phiPoly (k : ℕ) (x : ℝ) := partialSum x (x^2/2) oddDivisor k

theorem magnitude_linear (u x : ℝ) (k : ℕ) :
    magnitude u x k = u*magnitude 1 x k := by
  induction k with
  | zero => simp [magnitude]
  | succ k ih =>
    rw [magnitude,magnitude,ih]
    ring

theorem odd_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z => term z (z^2/2) oddDivisor (n+1)) (magnitude 1 (x^2/2) (n+1)) x := by
  have he : HasDerivAt (fun z => z^2/2) x x :=
    (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv (by norm_num)
  have he' := ((hasDerivAt_id' x).mul ((magnitude_deriv n _).comp x he)).div_const
    (oddDivisor (n+1))
  have eq : (fun z => term z (z^2/2) oddDivisor (n+1)) =
      (fun z => z*magnitude 1 (z^2/2) (n+1)/oddDivisor (n+1)) := by
    ext z
    unfold term
    rw [magnitude_linear]
  rw [eq]
  refine he'.congr_deriv ?_
  simp only [Function.comp_apply,oddDivisor,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_succ]
  rw [magnitude]
  field_simp
  ring

theorem phiPoly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (phiPoly n) (expPoly n (x^2/2)) x := by
  induction n with
  | zero => exact hasDerivAt_id' x
  | succ n ih =>
    rw [expPoly_succ]
    have he : phiPoly (n+1) = fun v => if (n+1)%2=1 then phiPoly n v -
        term v (v^2/2) oddDivisor (n+1) else phiPoly n v + term v (v^2/2) oddDivisor (n+1) := by
      ext v
      rw [phiPoly,partialSum]
      rfl
    rw [he]
    split
    · exact ih.sub (odd_deriv n x)
    · exact ih.add (odd_deriv n x)

theorem phiPoly_zero (n : ℕ) : phiPoly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold phiPoly at ih ⊢
    rw [partialSum,ih]
    simp [term,magnitude_linear 0]

theorem phi_enclosed {F : ℝ → ℝ} (h0 : F 0 = 0)
    (hd : ∀ x, HasDerivAt F (Real.exp (-(x^2/2))) x) (x : ℝ) (hx : 0 ≤ x) :
    phiPoly 11 x ≤ F x ∧ F x ≤ phiPoly 12 x := by
  constructor
  · have hh := scalar_compare _ _ (fun y => (hd y).sub (phiPoly_deriv 11 y))
      (fun y _ => sub_nonneg.mpr ((exp_enclosed 11 _ (by positivity)).2 rfl)) x hx
    simpa [phiPoly_zero,h0] using hh
  · have hh := scalar_compare _ _ (fun y => (phiPoly_deriv 12 y).sub (hd y))
      (fun y _ => sub_nonneg.mpr ((exp_enclosed 12 _ (by positivity)).1 rfl)) x hx
    simpa [phiPoly_zero,h0] using hh

end
end SAP.Lower.Box
