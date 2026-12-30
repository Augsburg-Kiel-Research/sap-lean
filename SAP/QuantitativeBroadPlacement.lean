/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadGrid

@[expose] public section

/-!
# Volume in one comparison cell

A body starting below the slab can overhang the lower end of the
cell. Its right endpoint is at least twice the lower slab boundary,
so the overhang costs at most one additional cell width.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset Tiny SAP.Quantitative.Trim.Matrix
variable {ι σ W : Type} [Fintype ι] {D : Survey σ W}
    {X : Instance ι} {test : Test ι σ} {roof : ℚ} {n : ℤ}
    {a b : σ} {x : W} {L R : ι → ℚ} {s u : Finset ι} {y : ι → ℝ}
    {P Q : Cell} {i j : ι}

def locate (n : ℤ) (L R : ι → ℚ) (i : ι) := Cell.choose (max (low n) (L i)) (R i)

def Wide (X : Instance ι) (s : Finset ι) (n : ℤ) (L R : ι → ℚ) :=
  ∀ i ∈ s, 4*X.height i < R i - max (low n) (L i)

omit [Fintype ι] in
theorem Wide.cell (h : Wide X s n L R) (hi : i ∈ s) :
    (locate n L R i).Holds (max (low n) (L i)) (R i) :=
  Cell.holds (by linarith only [h _ hi,X.pos i])

omit [Fintype ι] in
theorem Wide.fit (h : Wide X s n L R) (hi : i ∈ s) :
    (locate n L R i).s + X.height i ≤ (locate n L R i).t := by
  have he : X.height i < (locate n L R i).t - (locate n L R i).s :=
    Cell.fits (X.pos i) (h _ hi)
  linarith only [he]

omit [Fintype ι] in
theorem Wide.overhang (h : Wide X s n L R) (hc : Comparison D X test roof n a b x L R s y)
    (hi : i ∈ s) (hq : (locate n L R i).inRange Q.l Q.r) :
    Q.l-Q.width ≤ L i ∧ R i ≤ Q.r := by
  obtain ⟨hl,_,_,hr⟩ := h.cell hi
  have hu := (hr.trans_le hq.2).le
  have hb := hq.1.trans hl.le
  refine ⟨?_,hu⟩
  rcases le_max_iff.mp hb with hh|hh
  · have he : 2*low n ≤ R i := by
      rw [low,mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0)]
      exact (hc.reaches _ hi).1
    unfold Cell.r at hu
    linarith only [he,hu,hh,hc.lower _ hi]
  · exact (sub_le_self _ Q.pos.le).trans hh

omit [Fintype ι] in
theorem Wide.volume (h : Wide X s n L R) (hc : Comparison D X test roof n a b x L R s y)
    (hu : u ⊆ s) (hq : ∀ i ∈ u, (locate n L R i).inRange Q.l Q.r) :
    u.sum X.height ≤ 2*Q.width := by
  obtain ⟨t,ht⟩ := hc.active
  refine slot_volume (bottom := ((Q.l-Q.width:ℚ):ℝ)) hc.original.fits hu
    (fun i hi => ht _ (hu hi)) (mul_nonneg (by norm_num) Q.pos.le) ?_ ?_
  · intro i hi
    have hh := h.overhang hc (hu hi) (hq _ hi)
    exact (Rat.cast_le.mpr hh.1).trans (hc.original.range _ (hu hi)).1
  · intro i hi
    have hh := h.overhang hc (hu hi) (hq _ hi)
    apply (hc.original.range _ (hu hi)).2.trans
    rw [← Rat.cast_add,Rat.cast_le]
    exact hh.2.trans_eq (by unfold Cell.r; ring)

theorem Wide.capacity (h : Wide X s n L R) (hc : Comparison D X test roof n a b x L R s y)
    (hu : u ⊆ s) (hq : ∀ i ∈ u, (locate n L R i).inRange Q.l Q.r) :
    (↑(u.sum (coupon X j)):ℚ)*mesh X j ≤ Q.t - Q.s := by
  rw [Q.size]
  linarith only [h.volume hc hu hq,coupon_sum X u j]

end SAP.Quantitative.Trim.Broad
