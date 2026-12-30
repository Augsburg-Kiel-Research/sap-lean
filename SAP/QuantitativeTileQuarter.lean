/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileGroups

@[expose] public section

/-!
# Recovering a quarter in disjoint simultaneous families

Neither group indices nor common slots enter the algorithm. Inside a
guessed block the single-machine solver may use all eligible tasks.
Its guarantee only requires simultaneity in the comparison.
-/
namespace SAP.Quantitative.Tile
open Finset Rows
variable {ι : Type} [LinearOrder ι] (X : Instance ι) (all : Finset ι)

def cutStep (l r : ℚ) (b : Answer ι) :=
  join b (Windows.solve X (lower X b) (upper X b) (inner X all l r))

variable {X} {a : Answer ι} {s : Finset ι} {k : ℕ} {l r : ℚ} {y : ι → ℝ}
    {group : ι → ℕ} {point : ℕ → ℚ}

theorem cut_local (ha : Flush X a) (hd : Disjoint a.tasks all) (hs : s ⊆ all)
    (hy : X.Fits s y) (sep : ∀ i ∈ s, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
      (a.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ a.addr j)
    (h : Block X a s k l r) :
    Local X a (cutStep X all l r (segment X a l r)) s 4 l r := by
  let b := segment X a l r
  let u := inner X all l r
  have hb : Flush X b := segment_flush ha
  have hu : Disjoint b.tasks u := hd.mono (filter_subset _ _) (filter_subset _ _)
  have he : born X s l r ⊆ s := filter_subset _ _
  have hx : born X s l r ⊆ u := fun _ hi =>
    mem_filter.mpr ⟨hs (he hi),(mem_filter.mp hi).2.1,h.stop _ hi⟩
  have hw := comparison_windows hb hu hx (hy.restrict he) (by
    intro i hi j hj ne hm
    rw [segment_addr ha hj]
    exact sep i (he hi) j (mem_filter.mp hj).1 ne hm)
  have hv := Windows.solve_valid (all := u) (fun i _ => limits X b i)
  obtain ⟨good,gain⟩ := merge hb.valid hv.2 (hu.mono_right hv.1)
  refine ⟨good,?_,?_,?_⟩
  · intro i hi
    exact ⟨mem_union_left _ hi,(ite_eq_left hi).trans (segment_addr ha hi)⟩
  · intro i hi
    rcases mem_union.mp hi with hh|hh
    · exact Or.inl hh
    · exact Or.inr (mem_filter.mp (hv.1 hh)).2
  · obtain ⟨_,hc⟩ := h.common
    apply le_trans _ gain.ge
    apply add_le_add_right
    rw [div_le_iff₀ (by norm_num : (0:ℚ) < 4),mul_comm]
    exact Windows.quarter (fun i _ => limits X b i) hw hc hx

variable [Fintype ι]

def cut (X : Instance ι) (all : Finset ι) (k : ℕ) := run X (2*k) (cutStep X all)

theorem cut_valid (k : ℕ) : X.Valid (cut X all k) := run_valid _ _ _

theorem cut_bound (ha : Flush X a) (hd : Disjoint a.tasks all) (hs : s ⊆ all)
    (hy : X.Fits s y) (sep : ∀ i ∈ s, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
      (a.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ a.addr j)
    (hk : 0 < k) (h : Groups X a s group point k) :
    X.value a.tasks + X.value s/4 ≤ X.value (cut X all k).tasks := by
  apply run_bound (a := a)
  intro l _ hp
  obtain ⟨r,hr,hb⟩ := h.block ha hk hp
  exact ⟨r,hr,hb.lt,hb.size,cut_local all ha hd hs hy sep hb⟩

end SAP.Quantitative.Tile
