/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerData
public import SAP.Volume

@[expose] public section

/-! All tasks attaining their minimum at one tall task lie on its dominant side. -/
namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

theorem witness_side (hA : A ∈ Q.H) :
    ∃ a : Bool, ∀ i ∈ Q.S, Q.X.Meet i A → Q.r A = Q.s i → Q.D i = a := by
  obtain ⟨hl,d,ha,_⟩ := (graph Q.P Q.y Q.D fineδ).left_end hA
  refine ⟨d,fun i hi hm e => ?_⟩
  rcases Bool.eq_or_eq_not (Q.D i) d with hd|hd
  · exact hd
  have ht := (propsS hi).2.2.2.2
  rw [← e] at ht
  have he := access (propsS hi).2.1 hA hm
  rw [hd] at he
  have hv := (dominant hl ha).1
  change Q.room (!d) A < fraction * Q.r A at hv
  have hb := mul_le_mul_of_nonneg_right fraction_le
    (Rat.cast_pos (K := ℝ) |>.mpr (propsH hA).2.2.1).le
  unfold z h at he
  linarith only [he,hv,hb,ht,Q.X.height_pos i,Rat.cast_pos (K := ℝ) |>.mpr (propsH hA).2.2.1]

theorem witness_volume (hA : A ∈ Q.H) (hg : Q.r A ≤ g)
    (hu : u ⊆ Q.S) (ht : ∀ i ∈ u, Q.X.Active i t)
    (he : ∀ i ∈ u, Q.X.Meet i A ∧ Q.r A = Q.s i) :
    u.sum Q.X.height ≤ (1/2^37)*g := by
  obtain ⟨d,hd⟩ := witness_side hA
  have hv := Rat.cast_le (K := ℝ) |>.mpr hg
  have hpos := (propsH hA).2.2.1.trans_le hg
  apply slot_volume (inward_fits Q.hy d) (fun _ hi => (propsS (hu hi)).2.2.1)
    ht (by positivity) (bottom := (1-1/2^37)*(Q.r A:ℝ))
  · intro i hi
    obtain ⟨hm,e⟩ := he i hi
    rw [← hd i (hu hi) hm e,e]
    exact (propsS (hu hi)).2.2.2.2
  · intro i hi
    obtain ⟨hm,e⟩ := he i hi
    rw [← hd i (hu hi) hm e]
    have hb := (boundsS (hu hi)).2.2
    rw [← e] at hb
    change Q.z i ≤ _
    push_cast
    linarith only [hb,hv]

end SAP.Quantitative.Owner.Data
