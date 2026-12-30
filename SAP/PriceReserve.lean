/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceCells

@[expose] public section

namespace SAP.Quantitative.Price
open Finset
noncomputable section

variable {p : ℚ} {x y : ℝ} {a d : Bool} {t : ℕ}

theorem image_band (hp : 0 < p) (a d : Bool) (hx : 0 ≤ x) (hu : x ≤ (K:ℝ)*p) :
    (margin:ℝ)*p ≤ image a d p x ∧ image a d p x < (margin:ℝ)*p+2*K*p := by
  have h := Rat.cast_pos (K := ℝ) |>.mpr hp
  have lo := (increasing a d p).monotone hx
  rw [image_first h.le] at lo
  have hm := mul_pos mpos h
  have hl := Rat.cast_le (K := ℝ) |>.mpr (mul_le_mul_of_nonneg_right msmall hp.le)
  have hk := Rat.cast_le (K := ℝ) |>.mpr (mul_le_mul_of_nonneg_right kbig hp.le)
  push_cast at hl hk
  refine ⟨by linarith only [lo,hm],?_⟩
  have he : 0 ≤ ramp p x := le_min (by linarith only [hm])
    (mul_nonneg epos.le (le_max_left _ _))
  rw [image]
  split <;> linarith only [he,hl,hk,hm,hu,overhead hu]

structure Reserve (p h : ℚ) (x y : ℝ) (d : Bool) (b : Bundle t) : Prop where
  edge : b.1 = d
  lower : x+width t p ≤ start p b.2.1
  upper : (stop p b.2.2:ℝ)+width t p ≤ y
  fit : h ≤ stop p b.2.2 - start p b.2.1

theorem reserve {h : ℚ} (d : Bool) (hp : 0 < p) (hh : 0 < h)
    (hx : (margin:ℝ)*p ≤ x) (hy : y < (margin:ℝ)*p+2*K*p)
    (hl : (h:ℝ)+8*width t p ≤ y-x) : ∃ b : Bundle t, Reserve p h x y d b := by
  have hw := Rat.cast_pos (K := ℝ) |>.mpr (wd t hp)
  have he := Rat.cast_pos (K := ℝ) |>.mpr hh
  obtain ⟨i,hi,hu⟩ := locate t (x := x+2*width t p) hp (by linarith) (by linarith)
  obtain ⟨j,hj,hv⟩ := locate t (x := y-2*width t p) hp (by linarith) (by linarith)
  have se (l : Cell t) : (stop p l:ℝ) = start p l + (width t p:ℝ) := Rat.cast_add _ _
  rw [se] at hu
  refine ⟨(d,i,j),rfl,?_,?_,?_⟩
  · exact show x+width t p ≤ (start p i:ℝ) by linarith
  · exact show (stop p j:ℝ)+width t p ≤ y by linarith [se j]
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_sub]
    exact show (h:ℝ) ≤ (stop p j:ℝ) - start p i by linarith

theorem book (hp : 0 < p) (a d : Bool) {h : ℚ} (hh : Z t*p ≤ h)
    (hx : 0 ≤ x) (hu : x+h ≤ (K:ℝ)*p)
    (hu' : d = a → x+h ≤ (1-(spread:ℝ))*p) :
    ∃ b : Bundle t, Reserve p h (image a d p x) (image a d p (x+h)) d b := by
  have hp' := (mul_pos (Zp t) hp).trans_le hh
  have hl := le_add_of_nonneg_right (a := x) (Rat.cast_pos (K := ℝ) |>.mpr hp').le
  apply reserve d hp hp' (image_band hp _ _ hx (hl.trans hu)).1
    (image_band hp _ _ (hx.trans hl) hu).2
  rw [image_body a d (Rat.cast_pos.mpr hp).le hu' hl]
  have h := Rat.cast_le (K := ℝ) |>.mpr (fits_body hp hh)
  push_cast at h
  linarith

end
end SAP.Quantitative.Price
