/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceThreshold

@[expose] public section

/-! Transform just the tested edge near its mark limit. The map on the
other edge has constant slope. -/
namespace SAP.Quantitative.Price
open Cutoff (e n)
noncomputable section

def ramp (p x : ℝ) :=
  min (16*margin*p) ((e:ℝ)*max 0 (x-(1-spread)*p))
def image (a d : Bool) (p x : ℝ) :=
  (1+(stretch:ℝ))*x + 5*margin*p - if d = a then ramp p x else 0

variable {p x y : ℝ} {a d : Bool}
theorem mpos : 0 < (margin:ℝ) := Rat.cast_pos.mpr mp
theorem epos : 0 < (e:ℝ) := Rat.cast_pos.mpr (by norm_num [e,n])
theorem spos : 0 < (stretch:ℝ) := Rat.cast_pos.mpr sp
theorem e_lt : (e:ℝ) < 1 := by rw [Cutoff.cast_e]; norm_num [f]

theorem ramp_start (hp : 0 ≤ p) (h : x ≤ (1-(spread:ℝ))*p) : ramp p x = 0 := by
  rw [ramp,max_eq_left (sub_nonpos.mpr h),mul_zero,min_eq_right]
  exact mul_nonneg (mul_nonneg (by norm_num) mpos.le) hp

theorem ramp_end (hp : 0 ≤ p) (h : p ≤ x) : ramp p x = 16*margin*p := by
  apply min_eq_left
  have hh := Rat.cast_le (K := ℝ) |>.mpr loss_margin
  push_cast at hh
  refine (mul_le_mul_of_nonneg_right hh hp).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith only [h])) epos.le

theorem ramp_bound (p : ℝ) (h : x ≤ y) : ramp p y - ramp p x ≤ (e:ℝ)*(y-x) := by
  let c := (1-(spread:ℝ))*p
  have he : max 0 (y-c) ≤ y-x + max 0 (x-c) := by
    exact max_le (add_nonneg (sub_nonneg.mpr h) (le_max_left _ _))
      (by linarith only [le_max_right (0:ℝ) (x-c)])
  rw [sub_le_iff_le_add,ramp,ramp,← min_add_add_left]
  apply le_min
  · exact (min_le_left _ _).trans (le_add_of_nonneg_left (mul_nonneg epos.le (sub_nonneg.mpr h)))
  · rw [← mul_add]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left he epos.le)

theorem slope (a d : Bool) (p : ℝ) (h : x ≤ y) :
    (1-(e:ℝ))*(y-x) ≤ image a d p y - image a d p x := by
  unfold image
  split
  · linarith only [ramp_bound p h,mul_nonneg spos.le (sub_nonneg.mpr h)]
  · linarith only [mul_nonneg spos.le (sub_nonneg.mpr h),mul_nonneg epos.le (sub_nonneg.mpr h)]

theorem increasing (a d : Bool) (p : ℝ) : StrictMono (image a d p) := by
  intro x y h
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr e_lt) (sub_pos.mpr h))
    (slope a d p h.le))

theorem image_first (hp : 0 ≤ p) (a d : Bool) : image a d p 0 = 5*margin*p := by
  have hs : (spread:ℝ) ≤ 1/4 := by simpa using Rat.cast_le (K := ℝ) |>.mpr tsmall
  have he := ramp_start hp (mul_nonneg (by linarith only [hs] : (0:ℝ) ≤ 1-spread) hp)
  simp [image,he]

theorem overhead (h : x ≤ (K:ℝ)*p) : (stretch:ℝ)*x ≤ (margin:ℝ)*p := by
  apply (mul_le_mul_of_nonneg_left h spos.le).trans
  rw [← mul_assoc,← Rat.cast_mul,stretch_mul]

theorem test_top (a : Bool) (hp : 0 ≤ p) (h : p ≤ x) (hu : x ≤ (K:ℝ)*p) :
    image a a p x ≤ x-10*margin*p := by
  rw [image,ite_eq_left rfl,ramp_end hp h]
  linarith only [overhead hu]

theorem other_top (h : d ≠ a) (hu : x ≤ (K:ℝ)*p) :
    image a d p x ≤ x+6*margin*p := by
  rw [image,ite_eq_right h]
  linarith only [overhead hu]

theorem image_body (a d : Bool) (hp : 0 ≤ p)
    (hu : d = a → y ≤ (1-(spread:ℝ))*p) (h : x ≤ y) :
    image a d p y - image a d p x = (1+(stretch:ℝ))*(y-x) := by
  unfold image
  split
  next hd => rw [ramp_start hp (hu hd),ramp_start hp (h.trans (hu hd))]; ring
  · ring

end
end SAP.Quantitative.Price
