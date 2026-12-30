/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepHidden

@[expose] public section

/-! A floor query is needed outside its lifetime only up to the nearest qualifying slot on either side. No propagation history is stored. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def trailing (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :=
  T.last j < t ∧ ∀ u ∈ Ioo (T.last j) t, ¬L.Qualifier T R j u

def leading (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :=
  t < T.first j ∧ ∀ u ∈ Ioo t (T.first j), ¬L.Qualifier T R j u

def probe (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :=
  Here T j t ∨ L.trailing T R j t ∨ L.leading T R j t


instance decQualifier (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :
    Decidable (L.Qualifier T R j t) := by
  have he : (∃ A, L.TallAt T t A) ↔ ∃ A ∈ L.H, Here T A t := Iff.rfl
  rw [Qualifier,he]
  infer_instance

instance decTrailing (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :
    Decidable (L.trailing T R j t) := by unfold trailing; infer_instance

instance decLeading (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :
    Decidable (L.leading T R j t) := by unfold leading; infer_instance

instance decProbe (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :
    Decidable (L.probe T R j t) := by unfold probe; infer_instance

theorem Physical.detect (h : L.Physical X R) (hr : 0 ≤ R) (hk : k ∈ L.F)
    (hu : L.u k ≤ X.height j) (T : Schedule X m) :
    ∃ t, Here T k t ∧ L.Qualifier T R j t := by
  obtain ⟨t,hk',he,A,hp,_⟩ := h.floor_witness T hk
  have hh := h.width_bounds T hr t.val
  have hn := (div_nonneg (h.slack_ge T hr t.val) (by norm_num : (0:ℚ) ≤ 2^96)).trans hh.1
  exact ⟨t.val,hk'.2,⟨A,hp.1⟩,le_trans
    (mul_le_of_le_one_left hn (by norm_num)) ((hh.2.trans_eq he).trans hu)⟩

theorem trailing.cross (h : L.Physical X R) (hr : 0 ≤ R) (hk : k ∈ L.F)
    (hu : L.u k ≤ X.height j) (hj : L.trailing T R j t) (hk' : L.trailing T R k t) :
    T.first k ≤ T.last j := by
  obtain ⟨u,hu',hq⟩ := h.detect hr hk hu T
  exact le_of_not_gt fun he => hj.2 u (mem_Ioo.mpr
    ⟨he.trans_le hu'.1,hu'.2.trans_lt hk'.1⟩) hq

theorem leading.cross (h : L.Physical X R) (hr : 0 ≤ R) (hk : k ∈ L.F)
    (hu : L.u k ≤ X.height j) (hj : L.leading T R j t) (hk' : L.leading T R k t) :
    T.first j ≤ T.last k := by
  obtain ⟨u,hu',hq⟩ := h.detect hr hk hu T
  exact le_of_not_gt fun he => hj.2 u (mem_Ioo.mpr
    ⟨hk'.1.trans_le hu'.1,hu'.2.trans_lt he⟩) hq

end Scene
end SAP.Quantitative.Saturation
