/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepProbeCode

@[expose] public section

/-! The complete visible list, including any search crossing an exterior cut, has bounded size independent of input precision. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def probes (T : Schedule X m) (L : Scene ι) (R : ℚ) (t : ℕ) (x y : ℚ) :=
  L.F.filter fun j => L.probe T R j t ∧ x ≤ X.height j ∧ L.u j < y

theorem probes_size {x y : ℚ} (h : L.Physical X R) (hr : 0 ≤ R) (hx : 0 < x)
    (n : ℕ) (hy : y ≤ n*x) : (L.probes T R t x y).card ≤ 3 * ((n+1)*n) := by
  let f := L.stamp T t x n
  let codes := range 3 ×ˢ (range (n+1) ×ˢ range n)
  have hits : (L.probes T R t x y).image f ⊆ codes := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨hj,_,_,hu⟩ := mem_filter.mp hj
    have hu' := ((h.walls _ hj).2.1.trans_lt hu).trans_le hy
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_iff.mpr (min_le_left _ _)),?_⟩⟩
    · change kind T t j < 3
      unfold kind
      split_ifs <;> decide
    exact mem_range.mpr (Nat.floor_lt (div_nonneg (h.body _ hj).1 hx.le) |>.mpr
      ((div_lt_iff₀ hx).mpr hu'))
  have inj : Set.InjOn f ↑(L.probes T R t x y) := by
    intro j hj k hk he
    obtain ⟨hj,hp,hj',hu⟩ := mem_filter.mp hj
    obtain ⟨hk,hq,hk',hv⟩ := mem_filter.mp hk
    obtain ⟨he₁,he₂,he₃⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have hc := shared_height h hx hj' hk (hv.trans_le hy) he₂
    have hd := shared_height h hx hk' hj (hu.trans_le hy) he₂.symm
    exact same_bottom h hx hj hk hj' hk' (shared_slot h hr hj hk hc hd hp hq he₁) he₃
  rw [← card_image_of_injOn inj]
  exact (card_le_card hits).trans_eq (by simp [codes])

theorem probe_bound (T : Schedule X m) (h : L.Physical X R) (hr : 0 ≤ R)
    (t a : ℕ) (g : ℤ) :
    (L.probes T R t (cutoff a g) (level a (g+1))).card ≤ 3 * ((budget+1)*budget) :=
  probes_size h hr (cutoff_pos _ _) _ (cutoff_ratio _ _).le

end Scene
end SAP.Quantitative.Saturation
