/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabAnchors

@[expose] public section

/-!
# Reduction to windows more than four times the body height

Short windows cost a factor eight. The remaining comparison
is restricted to genuinely wide clipped windows.
-/
namespace SAP.Quantitative.Trim
open Finset Tiny Time
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]

namespace Matrix
variable (D : Survey σ W) (X : Instance ι) (test : Test ι σ)
    (roof : ℚ) (n : ℤ) (V : Finset ℚ) (P : Matrix ι σ W)

def WideSolve :=
  Sound D X test roof (low n) (high roof n) P ∧
  ∀ a b x L R s y, Comparison D X test roof n a b x L R s y →
  (∀ i ∈ s, L i ∈ V ∧ R i ∈ V) →
  (∀ i ∈ s, 4*X.height i < R i - max (low n) (L i)) →
  ∀ v, 0 ≤ v → (∀ i ∈ s, v * X.height i ≤ X.profit i) →
    ∃ p, ((a,b),p) ∈ P ∧ D.pay x + v * s.sum X.height/732 ≤ D.score X p

def withShort := Matrix.best D X [Narrow.solve D X test roof n V,P]

variable {D X test roof n V P}

omit [LinearOrder ι] [Fintype ι] in
theorem best_earns {ls : List (Matrix ι σ W)} (hp : P ∈ ls)
    {a b : σ} {w : W} (hw : D.Path (low n) (high roof n) a b w)
    {p : Piece ι W} (hm : ((a,b),p) ∈ P) :
    ∃ q, ((a,b),q) ∈ Matrix.best D X ls ∧ D.score X p ≤ D.score X q := by
  have hh := mem_get.mpr (List.mem_flatten.mpr ⟨_,hp,hm⟩)
  cases ha : (get ls.flatten a b).argmax (D.score X) with
  | none => exact (List.ne_nil_of_mem hh (List.argmax_eq_none.mp ha)).elim
  | some z => exact ⟨z,mem_tabulate.mpr
      ⟨(D.first hw).1,(D.last hw).1,Option.mem_toList.mpr ha⟩,List.le_of_mem_argmax hh ha⟩

omit [LinearOrder ι] [Fintype ι] [DecidableEq σ] in
theorem Comparison.restrict {a b : σ} {x : W} {s u : Finset ι} {L R : ι → ℚ} {y : ι → ℝ}
    (h : Comparison D X test roof n a b x L R s y) (hu : u ⊆ s) :
    Comparison D X test roof n a b x L R u y :=
  ⟨h.path,h.short,h.regular,h.room,fun _ hi => h.reaches _ (hu hi),
    fun _ hi => h.small _ (hu hi),
    ⟨h.original.fits.restrict hu,fun _ hi => h.original.range _ (hu hi)⟩,
    h.active.imp (fun _ ht _ hi => ht _ (hu hi)),fun _ hi => h.lower _ (hu hi),
    fun _ hi => h.offers _ (hu hi)⟩

theorem WideSolve.solve (hf : WideSolve D X test roof n V P) :
    Solve D X test roof n V (withShort D X test roof n V P) := by
  constructor
  · apply sound_best
    intro M hM
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hM
    rcases hM with rfl|rfl
    · exact Narrow.sound _ _ _ _ _ _
    · exact hf.1
  intro a b x L R s y h hm v hv hp
  let short (i : ι) := R i - max (low n) (L i) ≤ 4 * X.height i
  let u := s.filter short
  let w := s.filter (fun i => ¬ short i)
  have su : u ⊆ s := filter_subset _ _
  have sw : w ⊆ s := filter_subset _ _
  obtain ⟨p,hp',h₁⟩ := Narrow.bound h (fun i hi => (hm i hi).2) su
    (fun _ hi => (mem_filter.mp hi).2) hv hp
  obtain ⟨q,hq',h₂⟩ := hf.2 _ _ _ _ _ w _ (h.restrict sw)
    (fun _ hi => hm _ (sw hi)) (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2)
    v hv (fun _ hi => hp _ (sw hi))
  have he : u.sum X.height + w.sum X.height = s.sum X.height :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← he,mul_add]
  rcases le_total (D.score X p) (D.score X q) with hle|hle
  · obtain ⟨z,hz,hg⟩ := best_earns (ls := [Narrow.solve D X test roof n V,P])
      (List.mem_cons_of_mem _ List.mem_cons_self) h.path hq'
    exact ⟨z,hz,by linarith only [h₁,h₂,hle,hg]⟩
  · obtain ⟨z,hz,hg⟩ := best_earns (ls := [Narrow.solve D X test roof n V,P])
      List.mem_cons_self h.path hp'
    exact ⟨z,hz,by linarith only [h₁,h₂,hle,hg]⟩

end Matrix

variable (X : Instance ι) (all : Finset ι) (F : Solvers ι)

def WideVolume :=
  ∀ (A : Scene ι) n, pow2 n ≤ A.left.extent X →
    Matrix.WideSolve (A.D X all) X (A.test X all) (A.left.extent X) n
      (Zone.values X A.p A.q A.d ∪ possible X A.p A.q A.d) (F A n)

def withShort : Solvers ι := fun A n =>
  Matrix.withShort (A.D X all) X (A.test X all) (A.left.extent X) n
    (Zone.values X A.p A.q A.d ∪ possible X A.p A.q A.d) (F A n)

theorem WideVolume.slab (h : WideVolume X all F) : Slab X all (search X all (withShort X all F)) :=
  Volume.slab X all (F := withShort X all F) (fun A n h' => (h A n h').solve)

end SAP.Quantitative.Trim
