/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCovariance

@[expose] public section

/-! # The expected Taylor inequality for one negatively correlated column -/

namespace SAP.Lower
open Finset Cube Sampler
noncomputable section

def InBox (η : ℝ) (x : Quad) := ∀ j, η ≤ x j ∧ x j ≤ 1-η

/-- A second-order Taylor bound on the interior box together with the
scaled row identity and the sign of the mixed partial derivatives. -/
def Taylor (J : Quad → ℝ) (η C : ℝ) : Prop :=
  ∀ x, InBox η x → ∃ (g r : Quad) (H : Fin 4 → Fin 4 → ℝ),
    (∀ i, 0 < r i) ∧ (∀ i j, H i j = H j i) ∧
    (∀ i j, i ≠ j → 0 ≤ H i j) ∧
    (∀ i, ∑ j, cov i j * H i j * r j = 0) ∧
    ∀ v : Quad, InBox η (fun j => x j + v j) →
      J x + (∑ i, g i*v i) + (1/2)*(∑ i, ∑ j, H i j * v i * v j) ≤
        J (fun j => x j + v j) + C * ∑ i, |v i|^3

def shift (d : Quad) (a : Atom) (i : Fin 4) := shock a i * d i

theorem shift_linear (d g : Quad) :
    (avg fun a => ∑ i, g i * shift d a i) = 0 := by
  rw [avg.sum]
  refine sum_eq_zero fun i _ => ?_
  have he : ∀ a, g i * shift d a i = (g i*d i) * shock a i := by intro; unfold shift; ring
  simp only [he,avg.mul,shock_mean,mul_zero]

theorem shift_quadratic (d : Quad) (H : Fin 4 → Fin 4 → ℝ) :
    (avg fun a => ∑ i, ∑ j, H i j * shift d a i * shift d a j) =
      ∑ i, ∑ j, (cov i j * H i j) * d i * d j := by
  simp only [avg.sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : ∀ a, H i j * shift d a i * shift d a j =
      (H i j*d i*d j) * (shock a i * shock a j) := by intro;unfold shift;ring
  simp only [he,avg.mul,shock_cov]
  ring

theorem shift_cubic (d : Quad) (a : Atom) :
    (∑ i, |shift d a i| ^ 3) ≤ 8*∑ i, |d i| ^ 3 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : |shock a i| ≤ 2 := by
    have hh : (√10 : ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
    have hp : (0:ℝ) ≤ √10 := Real.sqrt_nonneg _
    unfold shock chi
    rw [abs_div,abs_of_nonneg hp,div_le_iff₀ (by positivity)]
    cases atomBit a i <;> norm_num
    nlinarith
  rw [shift,abs_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) he 3).trans
    (by norm_num)) (by positivity)

theorem Taylor.step {J : Quad → ℝ} {η C : ℝ} (ht : Taylor J η C) (hC : 0 ≤ C)
    (x d : Quad) (hx : InBox η x) (hv : ∀ a, InBox η (fun i => x i + shift d a i)) :
    J x ≤ (avg fun a => J (fun i => x i + shift d a i)) + 8*C*∑ i, |d i|^3 := by
  obtain ⟨g,r,H,hr,hs,ho,hz,he⟩ := ht x hx
  have hp := scaled_psd (fun i j => cov i j * H i j) r hr
    (fun i j => by rw [hs i j];simp [cov,eq_comm])
    (fun i j hij => by
      rw [cov,ite_eq_right hij];exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (ho i j hij))
    hz d
  have hh := avg.mono (fun a => (he (shift d a) (hv a)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (shift_cubic d a) hC) _))
  rw [avg.add,avg.add,avg.const,shift_linear,avg.mul,shift_quadratic,avg.add,avg.const] at hh
  linarith

end
end SAP.Lower
