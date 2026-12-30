/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ThreeRows

@[expose] public section

/-! The three algorithms alone reach the threshold from above, assuming
the two structural theorems. A strict improvement needs additional scores. -/
namespace SAP.Quantitative.Cutoff
open Finset

theorem two_bound {opt part val score : ℝ} (ho : 0 ≤ opt)
    (hp : (3-f)*opt ≤ 3*part) (hl : 2 ≤ score)
    (hs : (score-2^16*f)*part ≤ 3*val) :
    opt ≤ (3/2+1/2^134)*val := by
  have ha := mul_nonneg (show 0 ≤ 3-f by norm_num [f]) ho
  have he : 9 ≤ (3/2+1/2^134)*(2-2^16*f)*(3-f) := by norm_num [f]
  have hv := mul_le_mul_of_nonneg_right he ho
  have ht := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (3/2+1/2^134)*(2-2^16*f) by norm_num [f])
  have he' : (2-2^16*f)*part ≤ 3*val :=
    (mul_le_mul_of_nonneg_right (sub_le_sub hl le_rfl) (by linarith only [ha,hp])).trans hs
  have hu := mul_le_mul_of_nonneg_left he' (show (0:ℝ) ≤ 3/2+1/2^134 by norm_num)
  linarith only [hv,ht,hu]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (g : Limits) (tag : ι ↪ Fin (Fintype.card ι))

structure Geometry : Prop where
  cuts : ∀ k ∈ range trials, Cuts X k ids g tag
  trim : ∀ k ∈ range trials, ∀ s y, X.Fits s y → Retained X k s → Trimmed X k g s y

theorem basic_approx (geom : Geometry X ids g tag) :
    X.Approx (3/2+1/2^134) (basic X ids hn all g tag).tasks
      (basic X ids hn all g tag).addr := by
  refine ⟨basic_valid X ids hn all g tag,?_⟩
  rintro s ⟨y,hy⟩
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_div,Rat.cast_one,Rat.cast_pow]
  simp only [Rat.cast_ofNat]
  rcases (X.value_nonneg s).eq_or_lt with hz | ho
  · rw [← hz,Rat.cast_zero]
    exact mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr (X.value_nonneg _))
  obtain ⟨k,hk,t,_,ht,hp,hs,_⟩ := finite_cutoff X hy
  have htpos : 0 < X.value t := by
    apply (Rat.cast_pos (K := ℝ)).mp
    have hh := mul_pos (show 0 < 3-f by norm_num [f]) (Rat.cast_pos (K := ℝ) |>.mpr ho)
    linarith only [hh,hp]
  obtain ⟨z,hz,a,ha,hs⟩ := two X ids hn all g tag k ht htpos hs
    (geom.trim k hk t y ht hs) (geom.cuts k hk)
  have ha' : a ∈ (List.range trials).flatMap (three X ids hn all g tag) :=
    List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (mem_range.mp hk),ha⟩
  have hv : (X.value a.tasks : ℝ) ≤ X.value (basic X ids hn all g tag).tasks :=
    Rat.cast_le.mpr (X.le_best ha')
  exact two_bound (Rat.cast_nonneg.mpr ho.le) hp hz
    (hs.trans (mul_le_mul_of_nonneg_left hv (by norm_num)))

end SAP.Quantitative.Cutoff
