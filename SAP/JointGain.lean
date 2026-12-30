/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointSelected
public import SAP.Third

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

open Quantitative.Cutoff (e cast_e score_C share)
noncomputable def loss (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (B : ℚ) :=
  wt P (deleted P y D B false) + wt P (deleted P y D B true)

noncomputable def miss (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) :=
  wt P (P.J \ (graph P y D coarseδ).J)

include h
theorem Visible.gain (g : Outer.Geometry P y) (hp : 0 < P.X.value P.s)
    (rich : P.X.value (deleted P y D B false) + P.X.value (deleted P y D B true) ≤
      64 * P.X.value U)
    {z : Answer ι}
    (gain : (1-2*e)*((1-e)*benchmark P y D U) ≤ P.X.value z.tasks) :
    let score := (P.mass hp).C - miss P y D + loss P y D B/2^6
    (score - 2^16*f)*(P.X.value P.s:ℝ) ≤ 3*(P.X.value z.tasks:ℝ) := by
  let V := benchmark P y D U
  have he : (1-2*f)*((1-f)*(V:ℝ)) ≤ P.X.value z.tasks := by
    rw [← cast_e]
    exact_mod_cast gain
  have hn : (0:ℝ) ≤ V := Rat.cast_nonneg.mpr (add_nonneg
    (add_nonneg (P.X.value_nonneg _) (P.X.value_nonneg _)) (P.X.value_nonneg _))
  have hs : U ⊆ P.S := fun _ hi => Pins.small (h.sub hi)
  have hj : (graph P y D coarseδ).J ⊆ P.J :=
    (graph P y D coarseδ).subJ _ (covers _ _ _ _)
  have hl := (Contact.large_spec g.large).2.2
  have lim : (V:ℝ) ≤ P.X.value P.s := by
    apply Rat.cast_le.mpr
    unfold V benchmark
    linarith only [P.parts,P.X.value_mono hs,P.X.value_mono hj,P.X.value_nonneg P.I,hl]
  have hp' : (0:ℝ) < P.X.value P.s := Rat.cast_pos.mpr hp
  have hf : (0:ℝ) ≤ f := by norm_num [f]
  have hv : (V:ℝ) = (P.rowC:ℝ) - P.X.value (P.J \ (graph P y D coarseδ).J) + P.X.value U := by
    have hu : P.X.value (P.J \ (graph P y D coarseδ).J) +
        P.X.value (graph P y D coarseδ).J = P.X.value P.J := sum_sdiff hj
    have eq : V = P.rowC - P.X.value (P.J \ (graph P y D coarseδ).J) + P.X.value U := by
      unfold V benchmark Classes.rowC
      linarith only [hu,hl]
    exact_mod_cast eq
  have hr : (P.X.value (deleted P y D B false):ℝ) + P.X.value (deleted P y D B true) ≤
      64 * (P.X.value U:ℝ) := by exact_mod_cast rich
  dsimp only [loss,miss,wt,share]
  rw [sub_mul,add_mul,sub_mul,score_C,div_mul_cancel₀ _ hp'.ne',
    div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ hp'.ne',div_mul_cancel₀ _ hp'.ne']
  linarith only [he,hv,hr,mul_nonneg (sq_nonneg f) hn,mul_nonneg hf hp'.le,
    mul_le_mul_of_nonneg_left lim hf]

end SAP.Joint
