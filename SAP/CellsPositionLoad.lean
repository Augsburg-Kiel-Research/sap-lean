/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionGeometry

@[expose] public section

/-! Reserve the auxiliary cell on the opposite edge. Even when both
sides move into it, the two source intervals together have length at
most one mesh step. -/
namespace SAP.Position
open Finset Cells
open Quantitative.Cutoff (e η n σ)
open Tiny (inward inward_fits)

structure Plan extends Ramp where
  edge : Bool
  large : unit 6432 ≤ α

def mass := 1-5*e
theorem mass_pos : 0 < mass := by norm_num [mass,e,n]
theorem mass_le : mass ≤ 1 := by norm_num [mass,e,n]

theorem mass_width (R : Ramp) (p : Place) :
    mass*((1+2*e^2)*grid.step p.2.1) ≤ R.width p := by
  have he : grid.γ ≤ e^2 := by rw [e_unit,← unit_mul]; exact unit_anti (by decide)
  have hl : 1-4*e^2 ≤ grid.ratio := by
    have hh := grid.load_ratio
    have hh' := le_mul_of_one_le_right (show 0 ≤ 1-4*grid.γ by linarith [grid.small])
      (le_add_of_nonneg_right (sq_nonneg grid.γ))
    linarith
  have h : mass*(1+2*e^2) ≤ (1-3*e)*grid.ratio :=
    le_trans (by norm_num [mass,e,n]) (mul_le_mul_of_nonneg_left hl (by norm_num [e,n]))
  rw [← mul_assoc]
  apply le_trans _ (R.width_le p)
  rw [Tiny.Grid.width,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (grid.step_pos _).le

variable {ι : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ} {room : ι → ℚ}
    {side : ι → Bool} {P : Plan} {i : ι} {p : Place}

structure Uses (P : Plan) (X : Instance ι) (y : ι → ℝ) (room : ι → ℚ)
    (side : ι → Bool) (i : ι) (p : Place) : Prop where
  pos : 0 < room i
  tiny : X.height i ≤ σ*room i
  located : grid.Location (room i) (inward X y (side i) i) p.2
  regular : p.2.2.val ≠ grid.n → side i = p.1
  reserve : p.2.2.val = grid.n → p.1 ≠ P.edge ∧
    2*inward X y (side i) i ≤ grid.step p.2.1

theorem Uses.height (u : Uses P X y room side i p) :
    X.height i ≤ delta η * P.width p := P.toRamp.small u.pos u.located u.tiny

theorem Uses.slack (u : Uses P X y room side i p) :
    X.height i ≤ e^2 * grid.step p.2.1 := by
  have hw : grid.width p.2.1 ≤ grid.step p.2.1 :=
    mul_le_of_le_one_left (grid.step_pos _).le
      (grid.ratio_high.trans (by linarith [grid.pos]))
  have hd : 0 < delta η := delta_pos (by norm_num [η,e,n]) (by norm_num [η,e,n])
  apply u.tiny.trans
  apply (mul_le_mul_of_nonneg_right mesh_height u.pos.le).trans
  apply le_trans _ (mul_le_mul relative hw (grid.width_pos _).le (sq_nonneg e))
  linarith only [mul_le_mul_of_nonneg_left u.located.width hd.le,
    mul_pos hd (grid.width_pos p.2.1)]

theorem load (hy : X.Fits s y) (t : ℚ) {T : Finset ι} (hs : T ⊆ s)
    (ht : ∀ i ∈ T, X.Active i t) (hu : ∀ i ∈ T, Uses P X y room side i p) :
    mass*T.sum X.height ≤ P.width p := by
  have hw := grid.step_pos p.2.1
  apply le_trans _ (mass_width _ _)
  apply mul_le_mul_of_nonneg_left _ mass_pos.le
  by_cases h : p.2.2.val = grid.n
  · have half (a : Bool) (U : Finset ι) (hU : U ⊆ T) (ha : ∀ i ∈ U, side i = a) :
        U.sum X.height ≤ (1/2+e^2)*grid.step p.2.1 := by
      have h' := (inward_fits hy a)
      apply slot_volume (bottom := 0) h' (hU.trans hs) (fun _ hi => ht _ (hU hi))
        (by positivity) (fun _ hi => h'.bottom _ (hs (hU hi)))
      intro i hi
      have hh := Rat.cast_le (K := ℝ) |>.mpr (hu i (hU hi)).slack
      have hb := ((hu i (hU hi)).reserve h).2
      rw [ha i hi] at hb
      push_cast at hh ⊢
      linarith only [hb,hh]
    have h₀ := half true (T.filter fun i => side i = true) (filter_subset _ _)
      (fun _ hi => (mem_filter.mp hi).2)
    have h₁ := half false (T.filter fun i => ¬side i = true) (filter_subset _ _)
      (fun _ hi => Bool.eq_false_iff.mpr (mem_filter.mp hi).2)
    rw [← sum_filter_add_sum_filter_not T (fun i => side i = true)]
    linarith only [h₀,h₁]
  · apply slot_volume (bottom := (grid.source p.2:ℝ)) (inward_fits hy p.1) hs ht (by positivity)
    · intro i hi
      rw [← (hu i hi).regular h]
      exact (hu i hi).located.lower
    · intro i hi
      have hh := Rat.cast_le (K := ℝ) |>.mpr (hu i hi).slack
      rw [← (hu i hi).regular h]
      push_cast at hh ⊢
      linarith only [hh,(hu i hi).located.upper,
        mul_nonneg (sq_nonneg (e:ℝ)) (Rat.cast_pos (K := ℝ) |>.mpr hw).le]

end SAP.Position
