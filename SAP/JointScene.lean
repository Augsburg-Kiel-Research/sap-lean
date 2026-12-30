/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointSix

@[expose] public section

/-! Each task has one witness slot. At that slot the large supporting
task leaves an outer clearance and a narrow gap above it. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

structure Scene (X : Instance ι) (V : Finset ι) (y : ι → ℝ) (K : ℝ) where
  t : ι → ℚ
  base : ι → ℝ
  unit : 1 ≤ K
  fits : X.Fits V y
  here : ∀ i ∈ V, X.Active i (t i)
  lower : ∀ i ∈ V, base i ≤ y i
  high : ∀ i ∈ V, K*X.height i < base i
  upper : ∀ i ∈ V, ∀ j ∈ V, X.Active j (t i) → y j + X.height j ≤ base i + K*X.height i
  split : ∀ i ∈ V, ∀ j ∈ V, X.Active j (t i) →
    y j + X.height j ≤ K*X.height i ∨ base i ≤ y j

namespace Scene
open scoped Classical
variable {X : Instance ι} {V : Finset ι} {y : ι → ℝ} {K : ℝ}
    (R : Scene X V y K) {i j k : ι}

structure Small (i j : ι) : Prop where
  live : X.Active j (R.t i)
  inside : R.base i ≤ y j
  tiny : 4*K*X.height j < (X.height i:ℝ)

def Bad (d : Bool) (i j : ι) := R.Small i j ∧
  if d then y i + X.height i ≤ y j else y j + X.height j ≤ y i

noncomputable def trace : Trace ι where
  bad := R.Bad
  left i j := decide (R.t j < R.t i)

theorem load (hi : i ∈ V) (hj : j ∈ V) (act : X.Active j (R.t i)) :
    (X.height j:ℝ) ≤ K*X.height i := by
  rcases R.split _ hi _ hj act with h|h
  · exact (le_add_of_nonneg_left (R.fits.bottom _ hj)).trans h
  · linarith only [h,R.upper _ hi _ hj act]

variable {R}
theorem Small.out (h : R.Small i j) (hi : i ∈ V) (hj : j ∈ V) :
    ¬X.Active i (R.t j) := by
  intro act
  linarith only [R.load hj hi act,h.tiny,X.height_pos i]

theorem Small.below (h : R.Small i j) (hj : j ∈ V) (hk : k ∈ V)
    (l : y j + X.height j ≤ y i) (act : X.Active k (R.t j)) :
    y k + X.height k < y i + X.height i := by
  linarith only [R.upper _ hj _ hk act,R.lower j hj,l,h.tiny,X.height_pos j,X.height_pos i]

theorem apart (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
    (l : R.Bad false i j) (u : R.Bad true i k) :
    ¬X.Active k (R.t j) ∧ ¬X.Active j (R.t k) := by
  have above : y i + X.height i ≤ y k := u.2
  have below : y j + X.height j ≤ y i := l.2
  constructor
  · intro act
    linarith only [l.1.below hj hk below act,above,X.height_pos k]
  · intro act
    rcases R.split _ hk _ hj act with h|h
    · have h' := le_mul_of_one_le_left (X.height_pos i).le R.unit
      linarith only [R.high _ hi,h',l.1.inside,h,u.1.tiny,X.height_pos j,X.height_pos i]
    · linarith only [R.upper _ hk _ hk (R.here _ hk),above,below,h,u.1.tiny,
        X.height_pos i,X.height_pos j,X.height_pos k]

theorem interval {i : ι} {s t u : ℚ} (hs : X.Active i s) (hu : X.Active i u) (hst : s ≤ t)
    (htu : t ≤ u) : X.Active i t := ⟨hs.1.trans hst,htu.trans_lt hu.2⟩

end Scene
end SAP.Joint
