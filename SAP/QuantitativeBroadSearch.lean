/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadReference

@[expose] public section

/-!
# Solving the wide-window case

Enumerate both a minimum density and a maximum height as input
labels. Of the eighteen colors, one holds one eighteenth of the
comparison volume. Integer rounding and the final greedy packing
cost factors nine and four respectively.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset SAP.Quantitative.Trim.Matrix Tiny
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]
  (D : Survey σ W) (X : Instance ι) (test : Test ι σ) (roof : ℚ) (n : ℤ)
  (V : Finset ℚ)

def solve : Matrix ι σ W :=
  let ids := (univ : Finset ι).sort (· ≤ ·)
  gap D (low n) (high roof n) ++ tabulate D (fun a b =>
    ids.flatMap fun i => ids.flatMap fun j =>
     (Trial.get ((attempt D X test roof n b (price X i) j).run (grid roof n V)) a b).map
       (output X))

variable {D X test roof n V}

theorem sound (h : pow2 n ≤ roof) :
    Sound D X test roof (low n) (high roof n) (solve D X test roof n V) := by
  intro a b p hp
  rcases List.mem_append.mp hp with he|he
  · exact sound_gap _ _ _ he
  have hh := (mem_tabulate.mp he).2.2
  simp only [List.mem_flatMap,List.mem_map,Trial.mem_get] at hh
  obtain ⟨_,_,_,_,e,hm,rfl⟩ := hh
  exact valid h hm

theorem wide (h : pow2 n ≤ roof) :
    WideSolve D X test roof n V (solve D X test roof n V) := by
  refine ⟨sound h,?_⟩
  intro a b x L R s y hc hm hw v hv hp
  rcases s.eq_empty_or_nonempty with rfl|hs
  · obtain ⟨p,hp',hh⟩ := earn_gap (X := X) (read := D.atHeight a b x)
      a b x hc.path hc.short hc.regular (fun _ _ _ => rfl)
    exact ⟨p,List.mem_append.mpr (Or.inl hp'),by simpa using hh⟩
  obtain ⟨m,c,h₀,h₁⟩ := Cell.pick s (locate n L R) X.height hs
  let u := s.filter (fun i => Cell.color m (locate n L R i) = c)
  have hu : u ⊆ s := filter_subset _ _
  have hn : u.Nonempty := by
    have hu' : 0 < s.sum X.height := sum_pos (fun i _ => X.pos i) hs
    by_contra he
    have hh : s.sum X.height ≤ 18*u.sum X.height := h₁
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty,mul_zero] at hh
    exact hu'.not_ge hh
  obtain ⟨i,hi,hi'⟩ := exists_min_image u (price X) hn
  obtain ⟨j,hj,hj'⟩ := exists_max_image u X.height hn
  have hv' : v ≤ price X i := (le_div_iff₀ (X.pos i)).mpr (hp _ (hu hi))
  have hs' (z : ι) (hz : z ∈ u) : price X i * X.height z ≤ X.profit z :=
    (le_div_iff₀ (X.pos z)).mp (hi' _ hz)
  obtain ⟨e,he,he'⟩ := reference (hc.restrict hu) (fun _ hz => hw _ (hu hz))
    (fun _ hz => hm _ (hu hz)) ⟨m,c,fun _ hz => ⟨h₀ _ (hu hz),(mem_filter.mp hz).2⟩⟩
    hj hj' (hv.trans hv') hs'
  refine ⟨output X e,List.mem_append.mpr (Or.inr (mem_tabulate.mpr
    ⟨(D.first hc.path).1,(D.last hc.path).1,?_⟩)),?_⟩
  · simp only [List.mem_flatMap,List.mem_map,Trial.mem_get]
    exact ⟨i,(mem_sort _).mpr (mem_univ _),j,(mem_sort _).mpr (mem_univ _),e,he,rfl⟩
  · have hh : s.sum X.height ≤ 18*u.sum X.height := h₁
    have hs₀ : 0 ≤ s.sum X.height := sum_nonneg fun i _ => (X.pos i).le
    have hu₀ : 0 ≤ u.sum X.height := sum_nonneg fun i _ => (X.pos i).le
    linarith only [he',mul_nonneg hv hs₀,mul_le_mul_of_nonneg_left hh hv,
      mul_le_mul_of_nonneg_right hv' hu₀]

end SAP.Quantitative.Trim.Broad
