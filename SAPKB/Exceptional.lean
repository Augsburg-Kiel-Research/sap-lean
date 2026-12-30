/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.MixedEdges
public import SAP.CellsPosition
public import SAPKB.SideScore

@[expose] public section

namespace SAP.Quantitative.Cutoff
open Mixed Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (ids : List ι) (tag : ι ↪ Fin (Fintype.card ι))
    (all : ∀ i, i ∈ ids) {s : Finset ι} {y : ι → ℝ} {D : ι → Bool} (a : Bool)
    (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
include hy hd all

theorem extra_recovery :
    (1-e)^2*((classes X k s).rowC + X.value (extras X k s y D a)) ≤
      X.value (thirdAnswer X k ids fixed tag).tasks := by
  obtain ⟨hl,hu⟩ := narrow_edges X k s a hy hd
  rw [← price X k s y D a]
  exact one_edge X k ids tag all (Tiny.inward_fits hy a) (witnesses X k s a hy hd) hl hu

theorem extra_recovery_score (hp : 0 < X.value s) :
    Covers X s [thirdAnswer X k ids fixed tag]
      (((classes X k s).mass hp).C + share X s (extras X k s y D a)) := by
  let P := classes X k s
  let V := extras X k s y D a
  let z := thirdAnswer X k ids fixed tag
  have sub : X.value V ≤ X.value P.S := X.value_mono (filter_subset _ _)
  have hl : P.rowC + P.X.value V ≤ P.X.value P.s := by
    change P.X.value V ≤ P.X.value P.S at sub
    unfold Classes.rowC
    linarith only [P.parts,sub,P.X.value_nonneg P.I]
  have pos : 0 ≤ P.rowC + P.X.value V := add_nonneg
    (add_nonneg (add_nonneg (X.value_nonneg _) (X.value_nonneg _)) (X.value_nonneg _))
    (X.value_nonneg _)
  have gain : (1-f)^2*((P.rowC:ℝ) + X.value V) ≤ X.value z.tasks := by
    rw [← cast_e]
    exact_mod_cast extra_recovery X k ids tag all a hy hd
  have hn := Rat.cast_nonneg (K := ℝ) |>.mpr pos
  have lim := Rat.cast_le (K := ℝ) |>.mpr hl
  rw [Rat.cast_add] at hn lim
  have hp' : (0:ℝ) < P.X.value P.s := Rat.cast_pos.mpr hp
  have hf : (0:ℝ) ≤ f := by norm_num [f]
  refine ⟨z,List.mem_singleton_self _,?_⟩
  change (((P.mass hp).C + share P.X P.s V) - 2^16*f)*(P.X.value P.s:ℝ) ≤ 3*(P.X.value z.tasks:ℝ)
  rw [share,sub_mul,add_mul,div_mul_cancel₀ _ hp'.ne']
  change (1-f)^2*((P.rowC:ℝ) + P.X.value V) ≤ P.X.value z.tasks at gain
  linarith only [score_C P hp,gain,mul_nonneg (sq_nonneg f) hn,mul_nonneg hf hp'.le,
    mul_le_mul_of_nonneg_left lim hf]

end SAP.Quantitative.Cutoff
