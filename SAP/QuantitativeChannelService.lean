/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelSlab

@[expose] public section

/-!
# The cost of the simultaneous family

Optimize over the menu with fixed outside frontiers. The resulting
local gain pays for both crossing bodies and the two comparisons
in every sector. There is no need to identify the best sector.
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {all : Finset ι}
    {a : Answer ι} {l t r : ℚ} {s : Finset ι} {y : ι → ℝ} {f : Scene.Search ι} {G : ℚ}

theorem Slab.opportunity (hf : Slab X all f) (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (h : l < r)
    (hs : s ⊆ inner X all l r)
    (hy : Windows.InWindows X (lower X a) (upper X a) s y)
    (ht : t ∈ ends X) (hw : ∀ i ∈ s, X.Active i t)
    (hg : 0 ≤ G)
    (low : ∀ b ∈ menu X all f, (course X).src b = node X a l →
      (course X).dst b = node X a r → Tile.pay X b ≤ X.value (born X a.tasks l r) + G) :
    Opportunity X a y s G := by
  have cap (i : ι) (hi : i ∈ s) : lower X a i + X.height i ≤ upper X a i := by
    obtain ⟨hl,hu⟩ := hy.range i hi
    rw [← Rat.cast_le (K := ℝ),Rat.cast_add]
    linarith only [hl,hu]
  have ok (i : ι) (hi : i ∈ s) := (le_add_of_nonneg_right (a := lower X a i)
    (X.pos i).le).trans (cap i hi)
  have pay (b : Tile ι) (hb : b ∈ menu X all f) := low b hb
  refine ⟨hg,?_,?_⟩
  · intro i hi
    obtain ⟨b,hb,hl',hr',hp⟩ := one_request ha hd hl hr h (hs hi) (cap _ hi)
    have h₀ := pay b (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hb)))) hl' hr'
    exact le_of_add_le_add_left (hp.trans h₀)
  intro j hj k hk he p q d v hv hz
  have hs' (u : Finset ι) (hu : u ⊆ v) (i : ι) (hi : i ∈ u) :=
    And.intro (mem_filter.mp (hs (hv (hu hi)))).1 (And.intro (hw _ (hv (hu hi))) (he _ (hv (hu hi))))
  have hw' (u : Finset ι) (hu : u ⊆ v) :
      Windows.InWindows X (lower X a) (upper X a) u y :=
    ⟨hy.fits.restrict (hu.trans hv),fun _ hi => hy.range _ (hv (hu hi))⟩
  have h₁ := (mem_filter.mp (hs hj)).2.1
  have h₂ := (mem_filter.mp (hs hk)).2.2
  let R (i : ι) := Zone.reach X a p q i d
  constructor
  · let u := v.filter (High X R)
    have hu : u ⊆ v := filter_subset _ _
    obtain ⟨b,hb,hl',hr',hp⟩ := Scene.close_bound ha hd hl hr ht (ok _ hj) (ok _ hk)
      (hw _ hj) (hw _ hk) h₁ h₂ rfl rfl (hs' u hu) (hw' u hu)
      (fun i hi => hz _ (hu hi)) (fun _ hi => (mem_filter.mp hi).2)
    have h₀ := pay b (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hb)))) hl' hr'
    change X.value u ≤ 604 * G
    linarith only [hp,h₀,hg]
  · let u := v.filter (fun i => ¬High X R i)
    have hu : u ⊆ v := filter_subset _ _
    obtain ⟨b,hb,hl',hr',hp⟩ := hf.bound ha hd hl hr ht (ok _ hj) (ok _ hk)
      (hw _ hj) (hw _ hk) h₁ h₂ rfl rfl (hs' u hu) (hw' u hu)
      (fun i hi => hz _ (hu hi)) (fun _ hi => (mem_filter.mp hi).2)
    have h₀ := pay b (List.mem_append.mpr (Or.inr hb)) hl' hr'
    have h₃ : proceeds X u R / 1480 ≤ G := le_of_add_le_add_left (hp.trans h₀)
    change proceeds X u R ≤ 1480 * G
    linarith only [h₃]

end SAP.Quantitative.Trim
