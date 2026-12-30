/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceUse
public import SAP.PriceFiltered

@[expose] public section

/-! The two alternatives at a least window and the availability of
each cell they use throughout a task's lifetime. -/
namespace SAP.Quantitative.Price
open Finset
open Position (Sides Choice sub_near)
open Tiny (inward inward_fits)
open Cutoff (σ)
noncomputable section

variable {ι : Type} [DecidableEq ι] {P : Classes ι} {V : Plan} {y : ι → ℝ} {a : Bool}
    {D : ι → Bool} {U : Finset ι} {r t : ℕ} {i j : ι} {k : ℤ}

theorem placement (hy : P.X.Fits P.s y) (hd : Sides P y D) (hs : P.τ = σ)
    (hu : U ⊆ (graph P y D V.δ).left a) (ht : t ∈ range trials)
    (hi : i ∈ keeps P V y D a U r t) (hk : level P V y a U r i = k) :
    (∃ b : Bundle t, Big P.X y D a (V.scale k) i b) ∨
    (∃ u : Place t, Little P.X y D a (V.scale k) i u) := by
  obtain ⟨he,hx,hn⟩ := kept hi
  rw [hk] at hn
  obtain ⟨j,hj,hm,hc,hb⟩ := assigned hy hu he hk
  have hp := V.positive k
  have hnear := near_sub he
  have hl := (inward_fits hy (D i)).bottom i (sub_near P hnear)
  have hc' := Rat.cast_le (K := ℝ) |>.mpr hb
  rw [Rat.cast_mul] at hc'
  have hu' := (hd.range _ hnear).trans hc'
  rcases le_or_gt (Z t*V.scale k) (P.X.height i) with h|h
  · left
    have hj' : i ∈ P.J := by
      refine mem_filter.mpr ⟨hnear,?_⟩
      rw [hs]
      have hσ : 0 < σ := (Rat.cast_pos (K := ℝ)).mp (by rw [Cutoff.cast_σ]; exact sigma_pos)
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hσ.le)
      rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right (threshold ht) hp).trans_le h
    refine book hp _ _ h hl hu' fun e => ?_
    rw [e]
    exact (before_ramp hy hd hu he hk hx hj' e).le
  · right
    have hs' : P.X.height i ≤ Z (t+1)*V.scale k := le_of_not_ge fun h' => hn ⟨h',h⟩
    obtain ⟨lo,up⟩ := image_band hp a (D i) hl
      ((le_add_of_nonneg_right (P.X.height_pos i).le).trans hu')
    obtain ⟨c,hc,hc'⟩ := locate t hp lo up
    exact ⟨(D i,c),rfl,hc,hc',hs'.trans (small_body _ hp)⟩

theorem available (hy : P.X.Fits P.s y) (hd : Sides P y D)
    (hu : U ⊆ (graph P y D V.δ).left a)
    (hi : i ∈ keeps P V y D a U r t) (hj : j ∈ marks P V y a U r)
    (hk : picked P V y a r j = k) {c : Choice} (hz : Shift P V y a j k c)
    {u : Place t} (ha : Access P.X y D a (V.scale k) i u) (hm : P.X.Meet i j) :
    stop (V.scale k) u.2 ≤ Position.Layer.side P.X (j,c) u.1 := by
  obtain ⟨ht,hc⟩ := marked hy hu hj
  rw [hk] at hc
  have hh := hd.access i (near_sub (kept hi).1) j (mem_filter.mpr ⟨ht,hm⟩)
  have he := hz.free hy ht hc hh
  have hw := Rat.cast_le (K := ℝ) |>.mpr (width_small t (V.positive k))
  rw [Rat.cast_mul] at hw
  rw [ha.edge]
  exact (Rat.cast_le (K := ℝ)).mp (ha.top.trans ((add_le_add_right hw _).trans he))

end
end SAP.Quantitative.Price
