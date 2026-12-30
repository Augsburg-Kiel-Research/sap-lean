/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileConstant

@[expose] public section

/-!
# Compressing simultaneous families to bounded blocks

Different groups have disjoint lifetimes. Starting at a group's first
arrival, end a block at the last departure in that group. Every row
task meeting this block meets the first or the last task. Thus the
number of guesses is bounded by twice the individual overlap bound.
-/
namespace SAP.Quantitative.Tile
open Finset Rows
variable {ι : Type} (X : Instance ι) (a : Answer ι)

def neighbors (i : ι) := a.tasks.filter (X.Meet i)

structure Groups (s : Finset ι) (group : ι → ℕ) (point : ℕ → ℚ) (k : ℕ) : Prop where
  live : ∀ i ∈ s, X.Active i (point (group i))
  disjoint : ∀ i ∈ s, ∀ j ∈ s, group i ≠ group j → ¬ X.Meet i j
  size : ∀ i ∈ s, (neighbors X a i).card ≤ k

structure Block (s : Finset ι) (k : ℕ) (l r : ℚ) : Prop where
  lt : l < r
  size : (crossing X a.tasks l r).card ≤ 2*k
  common : ∃ t, ∀ i ∈ born X s l r, X.Active i t
  stop : ∀ i ∈ born X s l r, X.stop i ≤ r

variable {X a} {s : Finset ι} {group : ι → ℕ} {point : ℕ → ℚ} {k : ℕ} {l : ℚ}

variable [DecidableEq ι]

theorem hull {i j : ι} (h : X.Meet i j) :
    crossing X a.tasks (X.start i) (X.stop j) ⊆ neighbors X a i ∪ neighbors X a j := by
  intro u hu
  obtain ⟨hu,hl,hr⟩ := mem_filter.mp hu
  rcases lt_or_ge (X.start u) (X.stop i) with h'|h'
  · exact mem_union_left _ (mem_filter.mpr ⟨hu,hr,h'⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨hu,h.2.trans (h'.trans_lt (X.valid u)),hl⟩)

variable [Fintype ι]

theorem Groups.block (h : Groups X a s group point k) (ha : Flush X a)
    (hk : 0 < k) (hp : 0 < balance X a s 4 l) :
    ∃ r ∈ ends X, Block X a s k l r := by
  by_cases hn : ∃ i ∈ s, X.start i = l
  · obtain ⟨i,hi,rfl⟩ := hn
    let u := s.filter (fun j => group i = group j)
    obtain ⟨j,hj,hmax⟩ := exists_max_image u X.stop
      ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    have hm := X.meet_of_active (h.live i hi) (he.symm ▸ h.live j hj')
    have sub : born X s (X.start i) (X.stop j) ⊆ u := by
      intro q hq
      obtain ⟨hq,hl,hr⟩ := mem_filter.mp hq
      have hh : group i = group q := by
        by_contra ne
        rcases lt_or_ge (X.start q) (X.stop i) with hg|hg
        · exact h.disjoint i hi q hq ne ⟨hl.trans_lt (X.valid q),hg⟩
        · exact h.disjoint j hj' q hq (he ▸ ne)
            ⟨hm.2.trans (hg.trans_lt (X.valid q)),hr⟩
      exact mem_filter.mpr ⟨hq,hh⟩
    refine ⟨X.stop j,mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem _ (mem_univ _))),hm.1,?_,⟨point (group i),?_⟩,fun _ hq => hmax _ (sub hq)⟩
    · rw [two_mul]
      exact (card_le_card (hull hm)).trans ((card_union_le _ _).trans
        (Nat.add_le_add (h.size i hi) (h.size j hj')))
    · intro q hq
      obtain ⟨hu,eq⟩ := mem_filter.mp (sub hq)
      rw [eq]; exact h.live _ hu
  · obtain ⟨r,hr,hl,_⟩ := next_event hp
    let u := (ends X).filter (l < ·)
    have hu : u.Nonempty := ⟨r,mem_filter.mpr ⟨events_sub _ _ hr,hl⟩⟩
    let t := u.min' hu
    have ht := mem_filter.mp (u.min'_mem hu)
    have he (v : ℚ) (hv : v ∈ ends X) (h' : l < v) : t ≤ v :=
      min'_le _ _ (mem_filter.mpr ⟨hv,h'⟩)
    have empty : born X s l t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
      exact h₂.not_ge (he _ (mem_insert_of_mem (mem_union_left _
        (mem_image_of_mem _ (mem_univ _)))) (lt_of_le_of_ne h₁ (fun e => hn ⟨i,hi,e.symm⟩)))
    refine ⟨t,ht.1,ht.2,?_,⟨0,by simp [empty]⟩,by simp [empty]⟩
    exact (run_size ha (fun _ hv => he _ (events_sub _ _ hv))).trans (by omega)

end SAP.Quantitative.Tile
