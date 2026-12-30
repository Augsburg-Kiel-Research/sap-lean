/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileRuns

@[expose] public section

/-!
# Recovering the constant pairs with unknown rows

Use the uniform strip solver within each possible run. The time table
compares its answer with all sets of constant pairs at once, with
no supplied row labels, positions or event times.
-/
namespace SAP.Quantitative.Tile
open Finset Rows Cells
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m : ℕ}
    (T : Schedule X m) {a : Answer ι} {s : Finset ι} (all : Finset ι)
    {l r : ℚ} {y : ι → ℝ}

def constantStep (l r : ℚ) (b : Answer ι) := Runs.solve T b (inner X all l r)

def constant := run X 2 (constantStep T all)

theorem constant_valid : X.Valid (constant T all) := run_valid _ _ _

attribute [local irreducible] Runs.gather

theorem constant_local (ha : Flush X a) (hd : Disjoint a.tasks all) (hs : s ⊆ all)
    (hy : X.Fits s y) (sep : ∀ i ∈ s, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
      (a.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ a.addr j)
    (hc : ∀ i ∈ s, ConstantPair X a i) (hr : r ∈ events X a) :
    Local X a (constantStep T all l r (segment X a l r)) s 3 l r := by
  let b := segment X a l r
  let u := inner X all l r
  have hb : Flush X b := segment_flush ha
  have hu : Disjoint b.tasks u := hd.mono (filter_subset _ _) (filter_subset _ _)
  have he : born X s l r ⊆ s := filter_subset _ _
  have hx : born X s l r ⊆ u := by
    intro i hi
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs hi,h₁,avoids_event (hc _ hi) hr h₂⟩
  refine ⟨(Runs.solve_spec T hb.valid hu).1,?_,?_,?_⟩
  · intro i hi
    exact ⟨mem_union_left _ hi,(ite_eq_left hi).trans (segment_addr ha hi)⟩
  · intro i hi
    rcases mem_union.mp hi with hh|hh
    · exact Or.inl hh
    · exact Or.inr (mem_filter.mp ((Runs.gather_spec T b u).1 hh)).2
  · apply Runs.solve_bound T hb hu hx (hy.restrict he)
    · intro i hi j hj ne hm
      rw [segment_addr ha hj]
      exact sep i (he hi) j (mem_filter.mp hj).1 ne hm
    · intro i hi
      have hh := (mem_filter.mp (hx hi)).2
      exact constant_inside (hc _ (he hi)) hh.1 hh.2

theorem constant_bound (ha : Flush X a) (hd : Disjoint a.tasks all) (hs : s ⊆ all)
    (hy : X.Fits s y) (sep : ∀ i ∈ s, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
      (a.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ a.addr j)
    (hc : ∀ i ∈ s, ConstantPair X a i) :
    X.value a.tasks + X.value s/3 ≤ X.value (constant T all).tasks := by
  apply run_bound (a := a)
  intro l _ hp
  obtain ⟨r,hr,hl,he⟩ := next_event hp
  exact ⟨r,events_sub _ _ hr,hl,run_size ha he,constant_local T all ha hd hs hy sep hc hr⟩

end SAP.Quantitative.Tile
