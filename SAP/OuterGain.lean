/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterValue
public import SAP.Third

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

open Quantitative.Cutoff (shortNames)
open Quantitative.Saturation (prelim)
open Position (Sides extraNames)
open scoped Classical
variable {D : ι → Bool} {a : Bool} {r : Finset ι}

open Quantitative Quantitative.Cutoff
open Price (wt)

theorem Pick.gain (h : Pick P y D a far col r) (g : Geometry P y) (hp : 0 < P.X.value P.s)
    (rich : P.X.value (prelim P y D) ≤ 8*P.X.value r)
    {z : Answer ι}
    (gain : (1-e)^2*benchmark P (lo P y D a ∪ r) (up P y D a) ≤ P.X.value z.tasks) :
    let score := (P.mass hp).C - short P - wt P (extraNames P y D a) + wt P (prelim P y D)/8
    (score - 2^16*f)*(P.X.value P.s:ℝ) ≤ 3*(P.X.value z.tasks:ℝ) := by
  let V := benchmark P (lo P y D a ∪ r) (up P y D a)
  have he : (1-f)^2*(V:ℝ) ≤ P.X.value z.tasks := by
    rw [← cast_e]
    exact_mod_cast gain
  have hn : (0:ℝ) ≤ V := Rat.cast_nonneg.mpr (add_nonneg
    (add_nonneg (P.X.value_nonneg _) (P.X.value_nonneg _)) (P.X.value_nonneg _))
  have lim : (V:ℝ) ≤ P.X.value P.s := Rat.cast_le.mpr (h.bound g)
  have hp' : (0:ℝ) < P.X.value P.s := Rat.cast_pos.mpr hp
  have hf : (0:ℝ) ≤ f := by norm_num [f]
  have hv : (V:ℝ) = (P.rowC:ℝ) - P.X.value (shortNames P) -
      P.X.value (extraNames P y D a) + P.X.value r := by
    dsimp only [V]
    rw [h.value g,Rat.cast_add,Rat.cast_sub,Rat.cast_sub]
  have hr : (P.X.value (prelim P y D):ℝ) ≤ 8*(P.X.value r:ℝ) := by exact_mod_cast rich
  dsimp only [short,wt,share]
  rw [sub_mul,add_mul,sub_mul,sub_mul,score_C,div_mul_cancel₀ _ hp'.ne',
    div_mul_cancel₀ _ hp'.ne',div_mul_eq_mul_div,div_mul_cancel₀ _ hp'.ne']
  linarith only [he,hv,hr,mul_nonneg (sq_nonneg f) hn,mul_nonneg hf hp'.le,
    mul_le_mul_of_nonneg_left lim hf]

end SAP.Outer
