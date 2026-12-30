/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointCount

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

variable (F : Drawing R U d w t L)

open Contact
open Contact.Drawing (positive middle vertical time)
variable {v : Place P.X} [Fintype ι] (tag : ι ↪ Fin (Fintype.card ι))

def extent (B : ℚ) := spread B^2 + spread B
theorem spread_pos (B : ℚ) : 0 ≤ spread B := by unfold spread; positivity
theorem extent_pos (B : ℚ) : 0 ≤ extent B := add_nonneg (sq_nonneg _) (spread_pos B)

variable {x : ℚ} {m : Span} {J : Finset (Screen.Segment (Place P.X))}
    {s : Finset (Place P.X)}

include F
theorem Drawing.count_extra (safe : (screen P D B t).avoids J x m)
    (hit : ∀ i ∈ s, (screen P D B t).Hit J x m i)
    (small : ∀ i ∈ s, i.val.1 ∈ P.S) : (s.card:ℚ) ≤ extent B := by
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image s height ne
    obtain ⟨j,hj,hbot⟩ := exists_min_image s bot ne
    have hu := positive i
    have hs : s ⊆ t := fun _ h => (hit _ h).small
    have hv (k) (hk : k ∈ s) : (Time.body P.X k.val.1).Has x := (hit _ hk).live
    have hb (k) (hk : k ∈ s) : height k ≤ spread B*height i := by
      by_contra! h
      exact Screen.Hit.avoid safe (hit i hi) (hit k hk) (.inr
        ⟨small _ hi,small _ hk,.inl h⟩)
    have hh := F.count hs hv hu (l := bot j) (r := bot j+extent B*height i)
      (le_add_of_nonneg_right (mul_nonneg (extent_pos B) hu.le)) hmin (by
        intro k hk
        refine ⟨hbot _ hk,?_⟩
        have hc : center k ≤ center j + spread B * height j := by
          by_contra! h
          exact Screen.Hit.avoid safe (hit j hj) (hit k hk) (.inr
            ⟨small _ hj,small _ hk,.inr h⟩)
        unfold top extent
        unfold center at hc
        linarith only [hc,hb j hj,hb k hk,mul_le_mul_of_nonneg_left (hb j hj) (spread_pos B)])
    rw [add_sub_cancel_left] at hh
    exact le_of_mul_le_mul_right hh hu
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact extent_pos B

end SAP.Joint
