/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabOffer

@[expose] public section

/-!
# Reduction to a single bounded-ratio address interval
-/
namespace SAP.Quantitative.Trim
open Finset Tiny Time
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]

namespace Matrix
variable (D : Survey σ W) (X : Instance ι) (V : Finset ℚ) (roof : ℚ)
    (F : ℤ → Matrix ι σ W)

def dispatch (a b : σ) : List (Piece ι W) :=
  (D.options 0 roof a b).map (fun x => ⟨x,⟨∅,fun _ => 0⟩⟩) ++
  [true,false].flatMap fun p => get (chain D X roof F (parity V roof p) roof) a b

variable {D X V roof F} {test : Test ι σ} {s : Finset ι} {L R : ι → ℚ}
    {y : ι → ℝ} {a b : σ} {x : W}

omit [LinearOrder ι] [Fintype ι] in
theorem choose (h : ∀ i ∈ s, R i ∈ V) (hp : ∀ i ∈ s, 0 < R i ∧ R i ≤ roof) :
    ∃ c : Bool, proceeds X s R/1480 ≤
      ((parity V roof c).map (fun n => revenue X (part s R n)/740)).sum := by
  let g (n : ℤ) := revenue X (part s R n)/740
  have hs : s.image (scale R) ⊆ levels V roof := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_image_of_mem _ (h i hi), (Tiny.bracket (hp i hi).1).1.trans
      (hp i hi).2⟩
  have hw : proceeds X s R / 740 ≤ ∑ n ∈ levels V roof, g n := by
    simp only [proceeds,div_eq_mul_inv,sum_mul,g]
    exact sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => mul_nonneg
      (revenue_pos _ _) (by positivity))
  rw [← parity_sum V roof g] at hw
  rcases le_total ((parity V roof true).map g).sum ((parity V roof false).map g).sum with hh|hh
  · exact ⟨false,by change _ ≤ ((parity V roof false).map g).sum; linarith only [hh,hw]⟩
  · exact ⟨true,by change _ ≤ ((parity V roof true).map g).sum; linarith only [hh,hw]⟩

omit [Fintype ι] in
theorem dispatch_bound {V' : Finset ℚ}
    (h : Offer D X test V' roof a b x s L R)
    (ht : Exact D test 0 roof a b x s L R) (he : Regular D test 0 roof a b)
    (hy : Windows.InWindows X L R s y) (ha : ∃ t, ∀ i ∈ s, X.Active i t)
    (hs : ∀ i ∈ s, ¬High X R i) (hv : ∀ i ∈ s, R i ∈ V)
    (hf : ∀ n, pow2 n ≤ roof → Solve D X test roof n (V' ∪ V) (F n)) :
    ∃ p ∈ dispatch D X V roof F a b, D.Pack X test 0 roof a b p ∧
      D.pay x + proceeds X s R/1480 ≤ D.score X p := by
  by_cases hn : s.Nonempty
  · have hp (i : ι) (hi : i ∈ s) : 0 < R i ∧ R i ≤ roof := by
      have hh := hy.range i hi
      refine ⟨Rat.cast_pos (K := ℝ) |>.mp ?_,h.upper i hi⟩
      linarith only [hh.1,hh.2,X.height_pos i,Rat.cast_nonneg (K := ℝ) |>.mpr (h.lower _ hi).1]
    obtain ⟨c,hc⟩ := choose (X := X) hv hp
    obtain ⟨i,hi⟩ := hn
    have hr := (hp i hi).1.le.trans (hp i hi).2
    have hu := steps V roof c hr
    have hh := combine (g := fun j => revenue X (part s R j)/740) hu
      (fun j hj => (hf _ (hu.2.2.2 _ hj).1).1)
      (fun j hj => Earn.restrict h (hu.2.2.2 _ hj).1 F (hf _ (hu.2.2.2 _ hj).1) hv ht hy ha hs)
    obtain ⟨p,hp',hp''⟩ := hh.2 a b x h.path h.short he (fun _ _ _ => rfl)
    exact ⟨p,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨c,by cases c <;> simp,mem_get.mpr hp'⟩)),(hh.1 _ _ _ hp').pack he,
      (add_le_add_right hc _).trans hp''⟩
  · obtain ⟨q,hq,hp⟩ := D.realize h.path h.short
    refine ⟨⟨q,⟨∅,fun _ => 0⟩⟩,List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨_,hq,rfl⟩)),Survey.empty (D.valid hq),?_⟩
    simpa [not_nonempty_iff_eq_empty.mp hn,proceeds,Survey.score,Instance.value] using hp

end Matrix

variable (X : Instance ι) (all : Finset ι)

abbrev Solvers (ι : Type) := Scene ι → ℤ → Matrix ι (Scene.Mark ι) (Scene.Route ι)

def Volume (F : Solvers ι) :=
  ∀ (A : Scene ι) n, pow2 n ≤ A.left.extent X →
    Matrix.Solve (A.D X all) X (A.test X all) (A.left.extent X) n
      (Zone.values X A.p A.q A.d ∪ possible X A.p A.q A.d) (F A n)

def search (F : Solvers ι) : Scene.Search ι := fun A =>
  Matrix.dispatch (A.D X all) X (possible X A.p A.q A.d) (A.left.extent X) (F A)

theorem Volume.slab {F : Solvers ι} (h : Volume X all F) : Slab X all (search X all F) := by
  intro A a s y b c x L R ho hw ht hs
  exact Matrix.dispatch_bound ho.offer ho.limits ho.interval hw ⟨_,ht⟩ hs
    (fun _ _ => possible_mem ho.rows) (h A)

end SAP.Quantitative.Trim
