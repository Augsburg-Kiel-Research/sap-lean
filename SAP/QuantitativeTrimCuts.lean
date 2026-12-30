/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimFamily

@[expose] public section

/-!
# Lifting a common-cut estimate to an arbitrary family of blocks

The local answer must agree with the comparison only at the two
frontiers. Interior rows may change. The potential of a suffix uses
its minimum trimming loss and therefore cannot overcharge the local
losses on either side of the separating cut.
-/
noncomputable section
namespace SAP.Quantitative.Trim
open Finset Rows Tile
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    (X : Instance ι) (a : Answer ι) (s : Finset ι)

def promise (l : ℚ) :=
  X.value (Tile.tail X a.tasks l) + cost X a (Tile.tail X s l)/86000

def Serves (ts : List (Tile ι)) :=
  ∀ l ∈ ends X, ∀ r ∈ ends X, l < r → ∀ u ⊆ inner X s l r,
    (∃ t, ∀ i ∈ u, X.Active i t) →
    ∃ b ∈ ts, b.l = l ∧ b.r = r ∧ front X b.a l = front X a l ∧
      front X b.a r = front X a r ∧ X.value (born X a.tasks l r) + cost X a u/86000 ≤ pay X b

variable {X a s} {ts : List (Tile ι)} {k : ℕ} {l r : ℚ} {u : Finset ι}

omit [Fintype ι] in
theorem split_cost (h : Block X a s k l r) :
    cost X a (Tile.tail X s l) ≤ cost X a (born X s l r) + cost X a (Tile.tail X s r) := by
  apply subadditive
  · ext i
    simp only [Tile.tail,born,mem_union,mem_filter]
    constructor
    · rintro ⟨hi,hl⟩
      rcases lt_or_ge (X.start i) r with hh | hh
      · exact Or.inl ⟨hi,hl,hh⟩
      · exact Or.inr ⟨hi,hh⟩
    · rintro (⟨hi,hl,_⟩|⟨hi,hr⟩)
      · exact ⟨hi,hl⟩
      · exact ⟨hi,h.lt.le.trans hr⟩
  · exact fun i hi _ hj hm => hm.2.not_ge ((h.stop _ hi).trans (mem_filter.mp hj).2)

omit [Fintype ι] [LinearOrder ι] in
theorem promise_le : promise X a s l ≤ balance X a s 4 l := by
  unfold promise balance cost
  linarith only [X.value_nonneg (Tile.tail X s l),X.value_nonneg (best X a (Tile.tail X s l))]

theorem Serves.family (h : Serves X a s ts) (hv : ∀ t ∈ ts, Sound X t)
    (ha : Flush X a) (hu : u ⊆ s) {group : ι → ℕ} {point : ℕ → ℚ}
    (hg : Groups X a u group point k) (hk : 0 < k) :
    X.value a.tasks + cost X a u/86000 ≤ X.value (solve X ts (ends X).card).tasks := by
  have hh : Potential X ts (ends X) a (promise X a u) := by
    constructor
    intro l hl hp
    obtain ⟨r,hr,hb⟩ := hg.block ha hk (hp.trans_le promise_le)
    have hs : born X u l r ⊆ inner X s l r := fun _ hi => mem_filter.mpr
      ⟨hu (mem_filter.mp hi).1,(mem_filter.mp hi).2.1,hb.stop _ hi⟩
    obtain ⟨b,hm,hl',hr',hf,ht,he⟩ := h l hl r hr hb.lt _ hs hb.common
    refine ⟨b,hm,hl',hr' ▸ hr,hf,by rw [hr',ht],?_⟩
    rw [hr',promise,promise]
    linarith only [he,split_cost hb,split_tail (X := X) a.tasks hb.lt]
  let l := (ends X).min' (insert_nonempty _ _)
  have tail_eq (v : Finset ι) : Tile.tail X v l = v :=
    filter_true_of_mem (fun i _ => min'_le _ _ (mem_insert_of_mem
      (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
  have he : promise X a u l = X.value a.tasks + cost X a u/86000 := by
    rw [promise,tail_eq,tail_eq]
  rw [← he]
  exact hh.bound hv (min'_mem _ _)

theorem Serves.spread (h : Serves X a s ts) (hv : ∀ t ∈ ts, Sound X t)
    (ha : Flush X a) {scale : ℝ} (hw : 0 ≤ scale)
    (hl : 2-E ≤ scale*(X.value a.tasks:ℝ))
    (low : scale*(X.value (solve X ts (ends X).card).tasks:ℝ) ≤ 2+b)
    {start marks : ι → ℕ} {points : ℕ → ℚ} (hm : Shifts.Marked X s start marks points)
    (hc : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2^28) :
    ∃ v ⊆ s, Bands.Spread X a v ∧ scale*((X.value s:ℝ)-X.value v) ≤ densityBudget := by
  apply aggregate (start := start) hc hw
  intro j p
  apply fee hw hl low
  have hg : Groups X a (sample s start marks j p) (Shifts.block start (2^j) p)
      (fun z => points (Shifts.middle (2^j) p z)) (a.tasks.card+1) :=
    ⟨fun _ hi => hm.active_middle hi,fun _ hi _ hj => hm.different hi hj,
      fun _ _ => (card_filter_le _ _).trans (Nat.le_succ _)⟩
  exact h.family hv ha (filter_subset _ _) hg (Nat.succ_pos _)

end SAP.Quantitative.Trim
