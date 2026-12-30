/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabParity

@[expose] public section

/-!
# Restricting the comparison to a slab

The comparison supplies arbitrary qualifying names. They need
only enjoy the specified common lower bound on profit per height.
The tested interval on the slab is exactly the clipped window.
-/
namespace SAP.Quantitative.Trim.Matrix
open Finset Tiny
variable {ι σ W : Type} (D : Survey σ W) (X : Instance ι) (test : Test ι σ)
    (roof : ℚ) (n : ℤ) (a b : σ) (x : W)
    (L R : ι → ℚ) (s : Finset ι) (y : ι → ℝ)

structure Comparison : Prop where
  path : D.Path (low n) (high roof n) a b x
  short : D.short x
  regular : Regular D test (low n) (high roof n) a b
  room : pow2 n ≤ roof
  reaches : ∀ i ∈ s, pow2 n ≤ R i ∧ R i < pow2 (n+1) ∧ R i ≤ roof
  small : ∀ i ∈ s, ¬High X R i
  original : Windows.InWindows X L R s y
  active : ∃ t, ∀ i ∈ s, X.Active i t
  lower : ∀ i ∈ s, 0 ≤ L i
  offers : ∀ i ∈ s, ∀ z, low n ≤ z → z ≤ high roof n →
    (D.passes test a b x i z ↔ L i ≤ z ∧ z ≤ R i)

def Solve (V : Finset ℚ) (P : Matrix ι σ W) :=
  Sound D X test roof (low n) (high roof n) P ∧
  ∀ a b x L R s y, Comparison D X test roof n a b x L R s y →
  (∀ i ∈ s, L i ∈ V ∧ R i ∈ V) →
  ∀ v, 0 ≤ v → (∀ i ∈ s, v * X.height i ≤ X.profit i) →
    ∃ p, ((a,b),p) ∈ P ∧ D.pay x + v * s.sum X.height/740 ≤ D.score X p

variable {D X test roof n a b x L R s y} {P : Matrix ι σ W}

theorem Solve.bound {V : Finset ℚ} (h : Solve D X test roof n V P)
    (hc : Comparison D X test roof n a b x L R s y)
    (hm : ∀ i ∈ s, L i ∈ V ∧ R i ∈ V) :
    ∃ p, ((a,b),p) ∈ P ∧ D.pay x + revenue X s/740 ≤ D.score X p := by
  rcases revenue_mem X s with he|⟨i,hi,he⟩
  · rw [he]
    simpa using h.2 _ _ _ _ _ _ _ hc hm 0 le_rfl (fun _ _ => by simpa using X.profit_nonneg _)
  let v := price X i
  let u := bidders X s v
  have hu : u ⊆ s := filter_subset _ _
  have hv : 0 ≤ v := div_nonneg (X.profit_nonneg _) (X.pos _).le
  have hw : Comparison D X test roof n a b x L R u y :=
    ⟨hc.path,hc.short,hc.regular,hc.room,fun _ hj => hc.reaches _ (hu hj),
      fun _ hj => hc.small _ (hu hj),⟨hc.original.fits.restrict hu,
      fun _ hj => hc.original.range _ (hu hj)⟩,hc.active.imp (fun _ h _ hj => h _ (hu hj)),
      fun _ hj => hc.lower _ (hu hj),fun _ hj => hc.offers _ (hu hj)⟩
  rw [← he]
  exact h.2 _ _ _ _ _ _ _ hw (fun i hi => hm i (hu hi)) v hv (fun _ hj => (mem_filter.mp hj).2)

theorem Earn.restrict {r : ℚ} {V V' : Finset ℚ} (h : Offer D X test V r a b x s L R)
    (he : pow2 n ≤ r) (F : ℤ → Matrix ι σ W) (hf : Solve D X test r n (V ∪ V') (F n))
    (hv : ∀ i ∈ s, R i ∈ V')
    (ht : Exact D test 0 r a b x s L R)
    (hy : Windows.InWindows X L R s y) (ha : ∃ t, ∀ i ∈ s, X.Active i t)
    (hs : ∀ i ∈ s, ¬High X R i) :
    Earn D X test (low n) (high r n) (F n) (D.atHeight a b x) (revenue X (part s R n)/740) := by
  intro u v w hw hn hg hm
  let z := part s R n
  have sub : z ⊆ s := filter_subset _ _
  refine hf.bound (L := L) (R := R) (y := y) ⟨hw,hn,hg,he,?_,
    fun i hi => hs i (sub hi),⟨hy.fits.restrict sub,fun i hi => hy.range _ (sub hi)⟩,
    ha.imp (fun _ h _ hi => h _ (sub hi)),fun i hi => (h.lower _ (sub hi)).1,?_⟩
    (fun i hi => ⟨mem_union_left _ (h.lower _ (sub hi)).2,mem_union_right _ (hv _ (sub hi))⟩)
  · intro i hi
    have hh := hy.range i (sub hi)
    have hpos : 0 < R i := Rat.cast_pos (K := ℝ) |>.mp (by
      linarith only [hh.1,hh.2,X.height_pos i,
        Rat.cast_nonneg (K := ℝ) |>.mpr (h.lower _ (sub hi)).1])
    have hb := Tiny.bracket hpos
    have hs' : level (R i) = n := (mem_filter.mp hi).2
    rw [hs'] at hb
    exact ⟨hb.1,by rw [Tiny.succ]; exact hb.2,h.upper _ (sub hi)⟩
  · intro i hi z hl hr
    rw [Survey.passes,← hm _ hl hr]
    exact ⟨ht i (sub hi) z ((low_pos n).le.trans hl) (hr.trans (min_le_right _ _)),
      fun he => h.pass i (sub hi) z he.1 he.2⟩

end SAP.Quantitative.Trim.Matrix
