/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeHistorySolve

@[expose] public section

/-!
# An unknown-path comparison for near-origin tasks

All releases can vary with the path. Supplying a list containing
the possible release values suffices to obtain half the profit of
the simultaneous jobs while retaining the whole path reward.
-/
namespace SAP.Quantitative.Trim
open Finset Rows Thinning
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]

def points (X : Instance ι) (V : Finset ℚ) : Finset ℚ := insert 0
  ((V ×ˢ grid (insert 0 (univ.image X.height)) (Fintype.card ι)).image (fun z => z.1 + z.2))

def near (D : Survey σ W) (X : Instance ι) (test : Test ι σ) (V : Finset ℚ)
    (k : ℕ) (roof : ℚ) (b : σ) : History ι σ W :=
  ⟨D,X,test,(points X V).sort (· ≤ ·),k,roof,b⟩

variable {D : Survey σ W} {X : Instance ι} {test : Test ι σ} {V : Finset ℚ}
    {k : ℕ} {a b : σ} {w : W} {s : Finset ι} {L R : ι → ℚ} {t r : ℚ} {y : ι → ℝ}

structure Offer (D : Survey σ W) (X : Instance ι) (test : Test ι σ) (V : Finset ℚ)
    (r : ℚ) (a b : σ) (w : W) (s : Finset ι) (L R : ι → ℚ) : Prop where
  path : D.Path 0 r a b w
  short : D.short w
  lower : ∀ i ∈ s, 0 ≤ L i ∧ L i ∈ V
  upper : ∀ i ∈ s, R i ≤ r
  pass : ∀ i ∈ s, ∀ z, L i ≤ z → z ≤ R i → D.passes test a b w i z

omit [DecidableEq σ] [Fintype ι] [LinearOrder ι] in
theorem Offer.restrict (h : Offer D X test V r a b w s L R) {v : Finset ι} (hv : v ⊆ s) :
    Offer D X test V r a b w v L R :=
  ⟨h.path,h.short,fun _ hi => h.lower _ (hv hi),fun _ hi => h.upper _ (hv hi),
    fun _ hi => h.pass _ (hv hi)⟩

theorem Offer.high (h : Offer D X test V r a b w s L R) (hzero : 0 ∈ V)
    (hh : ∀ i ∈ s, R i ≤ (k:ℚ) * X.height i)
    (hy : Windows.InWindows X L R s y) (ht : ∀ i ∈ s, X.Active i t) :
    ∃ z ∈ (near D X test V k r b).solve a, D.pay w + X.value s/2 ≤ D.score X z := by
  let L' (i : ι) := if i ∈ s then L i else 0
  have hw : Windows.InWindows X L' R s y := ⟨hy.fits,fun i hi => by
    simpa [L',hi] using hy.range _ hi⟩
  obtain ⟨u,hu,hp,e,he,hd⟩ := Windows.list_half hw ht (subset_univ _)
  let A : Piece ι W := ⟨w,⟨u,fun i => e i - X.height i⟩⟩
  let H := near D X test V k r b
  have he' (i : ι) (hi : i ∈ u) :
      e i ∈ Windows.ends X L' univ ∧ L i + X.height i ≤ e i ∧ e i ≤ R i := by
    simpa [L',hu hi] using he i hi
  have lo (i : ι) (hi : i ∈ u) := le_sub_iff_add_le.mpr (he' i hi).2.1
  have up (i : ι) (hi : i ∈ u) := (he' i hi).2.2
  have good : H.Good ⟨0,a,∅⟩ A := by
    refine ⟨⟨h.path,?_,?_,?_,?_⟩,disjoint_empty_left _,?_,?_⟩
    · intro i hi
      exact ⟨(h.lower _ (hu hi)).1.trans (lo _ hi),
        (sub_add_cancel _ _).le.trans ((up i hi).trans (h.upper _ (hu hi)))⟩
    · intro i hi
      exact h.pass _ (hu hi) _ (lo i hi) ((sub_le_self _ (X.pos i).le).trans (up i hi))
    · intro i hi
      change D.passes test a b w i (e i - X.height i + X.height i)
      rw [sub_add_cancel]
      exact h.pass _ (hu hi) _ ((lo i hi).trans (sub_le_self _ (X.pos i).le)) (up i hi)
    · intro i hi j hj ne
      change e i - X.height i + X.height i ≤ e j - X.height j ∨
        e j - X.height j + X.height j ≤ e i - X.height i
      rw [sub_add_cancel,sub_add_cancel,le_sub_iff_add_le,le_sub_iff_add_le]
      exact hd _ hi _ hj ne
    · intro i hi
      exact (sub_add_cancel _ _).le.trans ((up i hi).trans (hh _ (hu hi)))
    · intro i hi
      change e i - X.height i + X.height i ∈ (points X V).sort (· ≤ ·)
      rw [sub_add_cancel,mem_sort]
      obtain ⟨⟨p,q⟩,hpq,eq⟩ := mem_image.mp (he' i hi).1
      obtain ⟨hl,hq⟩ := mem_product.mp hpq
      obtain ⟨j,_,hj⟩ := mem_image.mp hl
      change L' j = p at hj
      have hv : p ∈ V := hj ▸ (by
        unfold L'
        split
        next hj' => exact (h.lower _ hj').2
        next => exact hzero)
      rw [card_univ] at hq
      exact mem_insert_of_mem (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hv,hq⟩,eq⟩)
  obtain ⟨z,hz,hg⟩ := History.solve_bound good h.short (by simp [H,near,points])
  change D.pay w + X.value u ≤ D.score X z at hg
  exact ⟨z,hz,le_trans (add_le_add_right (by linarith only [hp] : X.value s/2 ≤ X.value u) _) hg⟩

end SAP.Quantitative.Trim
