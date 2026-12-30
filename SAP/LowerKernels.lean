/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerContinuous
public import SAP.LowerRadial

@[expose] public section

/-! # Continuous integrands for the three correlation integrals

Clamping the correlation parameter keeps the denominators positive.
Both `radius` and `smallRadius` fix every point of the integration
range `0 ≤ h ≤ 26/100`.
-/

namespace SAP.Lower.Gaussian
open Box Primitive Set
noncomputable section

def radius (h : ℝ) := min (3/4) (max h 0)
def smallRadius (h : ℝ) := min (3/10) (max h 0)

def f₂ (x h : ℝ) := D pi x (radius h)
def G₂ (x h : ℝ) := Φ x ^ 2 - integral (f₂ x) h

def arg (x h : ℝ) := B x (smallRadius h)
def corr (h : ℝ) := R (smallRadius h)

def f₃ (x h : ℝ) := f₂ x h * Φ (arg x h)
def G₃ (x h : ℝ) := Φ x ^ 3 - 3*integral (f₃ x) h

def f₄ (x h : ℝ) := f₂ x h * G₂ (arg x h) (corr h)
def G₄ (x h : ℝ) := Φ x ^ 4 - 6*integral (f₄ x) h

theorem radius_bounds (h : ℝ) : 0 ≤ radius h ∧ radius h ≤ 3/4 :=
  ⟨le_min (by norm_num) (le_max_right _ _),min_le_left _ _⟩

theorem small_bounds (h : ℝ) : 0 ≤ smallRadius h ∧ smallRadius h ≤ 3/10 :=
  ⟨le_min (by norm_num) (le_max_right _ _),min_le_left _ _⟩

theorem radius_eq {h : ℝ} (hh : Rad h) : radius h = h :=
  min_eq_right (by rw [max_eq_left hh.1];linarith [hh.2]) |>.trans (max_eq_left hh.1)

theorem small_eq {h : ℝ} (hh : Rad h) : smallRadius h = h :=
  min_eq_right (by rw [max_eq_left hh.1];linarith [hh.2]) |>.trans (max_eq_left hh.1)

theorem radius_cont : Continuous radius := continuous_const.min (continuous_id.max continuous_const)

theorem small_cont : Continuous smallRadius := continuous_const.min (continuous_id.max continuous_const)

theorem f₂_cont : Continuous fun p : ℝ × ℝ => f₂ p.1 p.2 := by
  have hr := radius_cont.comp (continuous_snd (X := ℝ))
  have hr' : ∀ p : ℝ × ℝ, 1-radius p.2 ≠ 0 := fun p => by linarith [(radius_bounds p.2).2]
  have hs : ∀ p : ℝ × ℝ, 2*pi*√(1-radius p.2*radius p.2) ≠ 0 := by
    intro p
    have hh : 0 < 1-radius p.2*radius p.2 := by
      nlinarith [(radius_bounds p.2).1,(radius_bounds p.2).2]
    have := pi_pos
    positivity
  exact (Real.continuous_exp.comp
    ((continuous_fst.mul continuous_fst).div (continuous_const.sub hr) hr').neg).div
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (hr.mul hr)))) hs

theorem f₂_cont_at (x : ℝ) : Continuous (f₂ x) :=
  f₂_cont.comp (continuous_const.prodMk continuous_id)

theorem G₂_cont (x h : ℝ → ℝ) (hx : Continuous x) (hh : Continuous h) :
    Continuous (fun t => G₂ (x t) (h t)) := by
  have he : Continuous (fun p : ℝ × ℝ => f₂ (x p.1) p.2) :=
    f₂_cont.comp ((hx.comp continuous_fst).prodMk continuous_snd)
  exact ((cdf_cont.comp hx).pow 2).sub (continuous_parameter (fun t => f₂ (x t)) h he hh)

theorem arg_cont (x : ℝ) : Continuous (arg x) := by
  have hr := small_cont
  have hs : ∀ h, (1-smallRadius h)*(1-2*smallRadius h) ≠ 0 := by
    intro h
    exact mul_ne_zero (by linarith [(small_bounds h).2]) (by linarith [(small_bounds h).2])
  exact continuous_const.mul (Real.continuous_sqrt.comp
    ((continuous_const.add hr).div
      ((continuous_const.sub hr).mul (continuous_const.sub (continuous_const.mul hr))) hs))

theorem corr_cont : Continuous corr :=
  small_cont.div (continuous_const.sub (continuous_const.mul small_cont))
    (fun h => by change 1-2*smallRadius h ≠ 0;linarith [(small_bounds h).2])

theorem f₃_cont (x : ℝ) : Continuous (f₃ x) :=
  (f₂_cont_at x).mul (cdf_cont.comp (arg_cont x))

theorem f₄_cont (x : ℝ) : Continuous (f₄ x) :=
  (f₂_cont_at x).mul (G₂_cont _ _ (arg_cont x) corr_cont)

end
end SAP.Lower.Gaussian
