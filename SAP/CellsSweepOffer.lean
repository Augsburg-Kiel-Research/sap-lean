/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSampleSurvey

@[expose] public section

/-! Exactly the visible portion of a trace determines the offer of a whole cell at the current rank. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

variable {a : ℕ} {g : ℤ} {p : Cell}

theorem palette_cap (hp : p ∈ Palette.palette R a g) :
    mesh.right p.2 ≤ level a (g+1) / 2^154 := by
  have hh := (mem_Ico.mp (Palette.member.mp hp).1).2
  have hu : p.2.1+1 ≤ 8*first a (g+1) - 154 := by omega
  apply (mesh.band p.2).2.trans
  apply (mul_le_of_le_one_left (positive _).le
    (show 1-3*mesh.γ ≤ 1 by linarith [mesh.pos])).trans
  refine (Tiny.mono.monotone hu).trans_eq ?_
  rw [pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0),
    show (2:ℚ)^(154:ℤ) = 2^154 from zpow_natCast _ 154]
  rfl

theorem palette_height (hp : p ∈ Palette.palette R a g) (ht : X.height i ≤ Palette.width p) :
    X.height i ≤ R ∧ X.height i < level a (g+1) := by
  have hh := ht.trans (show Palette.width p ≤ mesh.right p.2 from
    le_add_of_nonneg_left (Palette.left_nonneg p.2))
  exact ⟨hh.trans (Palette.member.mp hp).2,(hh.trans (palette_cap hp)).trans_lt
    (by linarith only [show 0 < level a (g+1) from positive _])⟩

def Offer (T : Schedule X m) (L : Scene ι) (a : ℕ) (g : ℤ) (t : ℕ) (p : Cell) :=
  (∀ A ∈ L.marks T t (level a (g+1)), mesh.right p.2 ≤ L.space X p.1 A) ∧
  (p.1 = L.a → ∀ j ∈ L.visible T t (cutoff a g) (level a (g+1)),
    mesh.right p.2 ≤ L.bottom j ∨ L.edge j ≤ mesh.left p.2)

instance (T : Schedule X m) (L : Scene ι) (a : ℕ) (g : ℤ) (t : ℕ) (p : Cell) :
    Decidable (L.Offer T a g t p) := by unfold Offer; infer_instance

theorem Physical.left_free (h : L.Physical X R) (hp : p ∈ Palette.palette R a g)
    (ho : L.Offer T a g t p) (ha : L.TallAt T t A) :
    mesh.right p.2 ≤ L.space X p.1 A := by
  by_cases hv : L.v A < level a (g+1)
  · exact ho.1 A (mem_filter.mpr ⟨ha.1,ha.2,hv⟩)
  have hh := (palette_cap hp).trans
    (div_le_div_of_nonneg_right (le_of_not_gt hv) (by norm_num))
  unfold space
  split
  · exact hh.trans (h.clear _ ha.1).1
  exact hh.trans (h.clear _ ha.1).2

theorem Physical.right_free (h : L.Physical X R) (hp : p ∈ Palette.palette R a g)
    (ho : L.Offer T a g t p) (he : p.1 = L.a) (hj : L.FloorAt T t j) :
    mesh.right p.2 ≤ L.bottom j ∨ L.edge j ≤ mesh.left p.2 := by
  by_cases hv : L.u j < level a (g+1)
  · by_cases hf : cutoff a g ≤ X.height j
    · exact ho.2 he _ (mem_filter.mpr ⟨hj.1,hj.2,hf,hv⟩)
    exact .inr ((hidden_clear h hj.1 (lt_of_not_ge hf)).2 _ hp)
  have hh := (palette_cap hp).trans
    (div_le_div_of_nonneg_right (le_of_not_gt hv) (by norm_num))
  exact .inl (hh.trans (h.walls _ hj.1).1)

theorem Physical.free (T : Schedule X m) (h : L.Physical X R) (hp : p ∈ Palette.palette R a g) :
    L.Free X i p ↔ ∀ t : Fin m, Here T i t.val → L.Offer T a g t.val p := by
  constructor
  · intro hf t ht
    constructor
    · intro A hA
      obtain ⟨ha,ha',_⟩ := mem_filter.mp hA
      exact hf.1 _ ha (ht.meet ha')
    intro he j hj
    obtain ⟨hj,hj',_⟩ := mem_filter.mp hj
    exact hf.2 he _ hj (ht.meet hj')
  intro hf
  constructor
  · intro A hA hm
    obtain ⟨t,hi,ha⟩ := overlap T hm
    exact h.left_free hp (hf _ hi) ⟨hA,ha⟩
  intro he j hj hm
  obtain ⟨t,hi,hj'⟩ := overlap T hm
  exact h.right_free hp (hf _ hi) he ⟨hj,hj'⟩

end Scene
end SAP.Quantitative.Saturation
