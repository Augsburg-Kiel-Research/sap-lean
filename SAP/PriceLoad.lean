/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceUse

@[expose] public section

/-! The load of an image cell follows by taking a minimum among the
active source addresses and using the lower slope bound. -/
namespace SAP.Quantitative.Price
open Finset Cells
open Tiny (inward inward_fits)
open Cutoff (e η n)
noncomputable section
variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {p : ℚ} {t : ℕ} {u : Place t} {s : Finset ι} {i j : ι}

theorem close (hi : Little X y D a p i u) (hj : Little X y D a p j u)
    (h : inward X y u.1 i ≤ inward X y u.1 j) :
    inward X y u.1 j - inward X y u.1 i ≤ ((1+2*e)*width t p:ℚ) := by
  have he := slope a u.1 p h
  have hl := hi.lower
  have hr := hj.upper
  unfold low at hl hr
  rw [← hi.edge] at hl
  rw [← hj.edge] at hr
  rw [stop,Rat.cast_add] at hr
  have hd : (1:ℝ) ≤ (1-(e:ℝ))*(1+2*(e:ℝ)) := by rw [Cutoff.cast_e]; norm_num [f]
  have hw : (0:ℝ) < width t p := by linarith only [he,hl,hr,mul_nonneg (sub_nonneg.mpr e_lt.le) (sub_nonneg.mpr h)]
  push_cast
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e_lt)
  linarith only [he,hl,hr,mul_le_mul_of_nonneg_right hd hw.le]

theorem load (hy : X.Fits s y) (hp : 0 < p) (x : ℚ) {W : Finset ι}
    (hs : W ⊆ s) (ht : ∀ i ∈ W, X.Active i x) (hu : ∀ i ∈ W, Little X y D a p i u) :
    Tiny.mass * W.sum X.height ≤ width t p := by
  have hw := wd t hp
  rcases W.eq_empty_or_nonempty with h|h
  · simpa only [h,sum_empty,mul_zero] using hw.le
  obtain ⟨i,hi,hl⟩ := W.exists_min_image (inward X y u.1) h
  have h₀ : W.sum X.height ≤ (1+3*e)*width t p := by
    have ep : 0 < e := by norm_num [e,n]
    apply slot_volume (bottom := inward X y u.1 i) (inward_fits hy u.1) hs ht (by positivity) hl
    intro j hj
    have hd : Cells.delta η ≤ e :=
      (delta_le_cube _).trans (by norm_num [η,e,n])
    have he := Rat.cast_le (K := ℝ) |>.mpr
      ((hu j hj).small.trans (mul_le_mul_of_nonneg_right hd hw.le))
    have hb := close (hu _ hi) (hu _ hj) (hl _ hj)
    push_cast at he hb ⊢
    linarith only [he,hb]
  apply (mul_le_mul_of_nonneg_left h₀ Tiny.mass_pos.le).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hw.le (by norm_num [Tiny.mass,e,n])

end
end SAP.Quantitative.Price
