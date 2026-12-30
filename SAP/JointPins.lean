/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointGap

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

structure Pins (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool) (B : ℚ) where
  fits : P.X.Fits P.s y
  sides : Sides P y D
  valid : Valid B
  floor : ι → ι
  tall : ι → ι
  slot : ι → ι
  pair : ∀ i ∈ deleted P y D B a, Pair P y D B i (floor i) (tall i) (slot i)

namespace Pins
theorem exists_pins (hy : P.X.Fits P.s y) (hs : Sides P y D) (a : Bool) (hb : Valid B) :
    Nonempty (Pins P y D a B) := by
  have choose (i : ι) : ∃ t : ι × ι × ι, i ∈ deleted P y D B a → Pair P y D B i t.1 t.2.1 t.2.2 := by
    by_cases h : i ∈ deleted P y D B a
    · obtain ⟨j,A,k,hp⟩ := (mem_filter.mp h).2
      exact ⟨(j,A,k),fun _ => hp⟩
    exact ⟨(i,i,i),fun hi => (h hi).elim⟩
  obtain ⟨t,ht⟩ := Classical.skolem.mp choose
  exact ⟨⟨hy,hs,hb,fun i => (t i).1,fun i => (t i).2.1,fun i => (t i).2.2,ht⟩⟩

variable (R : Pins P y D a B)

theorem sub (hi : i ∈ deleted P y D B a) : i ∈ T P y D a := (mem_filter.mp hi).1

theorem small (hi : i ∈ deleted P y D B a) : i ∈ P.S := (mem_T (sub hi)).1

theorem member (hi : i ∈ deleted P y D B a) : i ∈ P.s :=
  sub_near P (mem_filter.mp (small hi)).1

noncomputable def view : Scene P.X (deleted P y D B a) (inward P.X y a) B where
  t i := P.X.start (R.slot i)
  base i := P.X.height (R.floor i)
  unit := by exact_mod_cast R.valid.unit
  fits := (inward_fits R.fits a).restrict (fun _ hi => member hi)
  here i hi := (R.pair i hi).here
  lower i hi := by
    have h := R.pair i hi
    have hz := (inward_fits R.fits a).bottom (R.floor i)
      (sub_near P (mem_filter.mp h.explicit).1)
    exact (le_add_of_nonneg_left hz).trans (h.base R.fits R.sides R.valid (sub hi)).1
  high i hi := by
    have hl := (R.pair i hi).wide R.fits R.sides R.valid (sub hi)
    have hh := P.X.height_pos i
    have he : 1 ≤ (B:ℝ) := by exact_mod_cast R.valid.unit
    linarith only [hl,hh,le_mul_of_one_le_left hh.le he]
  upper i hi j hj := (R.pair i hi).within R.fits R.sides (sub hj)
  split i hi j hj act := by
    have h := R.pair i hi
    have hs := sub_near P (mem_filter.mp h.explicit).1
    have hf := inward_fits R.fits a
    have ne : j ≠ R.floor i := by rintro rfl; exact Outer.not_joint (small hj) h.explicit
    rcases hf.sep j (member hj) (R.floor i) hs ne (P.X.meet_of_active act h.small) with e|e
    · exact .inl (e.trans (h.base R.fits R.sides R.valid (sub hi)).2)
    · exact .inr ((le_add_of_nonneg_left (hf.bottom _ hs)).trans e)

end Pins
end SAP.Joint
