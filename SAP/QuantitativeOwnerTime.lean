/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLowComplete


public import SAP.JointPair
public import SAP.CellsSweepPhysical

@[expose] public section

/-!
# Time reversal for recovery

We use closed integer intervals representing the intersection graph
of the original lifetimes. Reversing this order changes no intersections.
-/
namespace SAP.Quantitative.Owner
open Finset
variable {ι : Type} {X : Instance ι}

structure Line (X : Instance ι) where
  l : ι → ℤ
  r : ι → ℤ
  lr : ∀ i, l i ≤ r i
  meets : ∀ i j, X.Meet i j ↔ l i ≤ r j ∧ l j ≤ r i

namespace Line
variable (L : Line X)

def ofSchedule {m : ℕ} (T : Cells.Schedule X m) : Line X where
  l i := T.first i
  r i := T.last i
  lr i := Int.ofNat_le.mpr (T.length i)
  meets i j := by simpa using (Path.Board.meet_iff T i j).symm

def rev : Line X where
  l i := -L.r i
  r i := -L.l i
  lr i := neg_le_neg (L.lr i)
  meets i j := by rw [L.meets,neg_le_neg_iff,neg_le_neg_iff,and_comm]

def atTime (i : ι) (t : ℤ) := L.l i ≤ t ∧ t ≤ L.r i

theorem rev_rev : L.rev.rev = L := by simp [rev]

theorem reverse (i : ι) (t : ℤ) : L.rev.atTime i (-t) ↔ L.atTime i t := by
  simp [atTime,rev,and_comm]

theorem left (i : ι) : L.atTime i (L.l i) := ⟨le_rfl,L.lr _⟩
theorem right (i : ι) : L.atTime i (L.r i) := ⟨L.lr _,le_rfl⟩

variable {L} {i j k : ι} {t u z : ℤ}
theorem atTime.meet (hi : L.atTime i t) (hj : L.atTime j t) : X.Meet i j :=
  (L.meets _ _).mpr ⟨hi.1.trans hj.2,hj.1.trans hi.2⟩

theorem atTime.interval (hi : L.atTime i t) (hj : L.atTime i z) (hu : t ≤ u)
    (hu' : u ≤ z) : L.atTime i u := ⟨hi.1.trans hu,hu'.trans hj.2⟩

theorem atTime.flip (hi : L.atTime i t) : L.rev.atTime i (-t) := (L.reverse _ _).mpr hi

theorem common (L : Line X) (h : X.Meet i j) :
    ∃ t, L.atTime i t ∧ L.atTime j t := by
  obtain ⟨a,b⟩ := (L.meets _ _).mp h
  exact ⟨max (L.l i) (L.l j),⟨le_max_left _ _,max_le (L.lr _) b⟩,
    le_max_right _ _,max_le a (L.lr _)⟩

theorem triple (L : Line X) (h : X.Meet i j) (g : X.Meet i k) (p : X.Meet j k) :
    ∃ t, L.atTime i t ∧ L.atTime j t ∧ L.atTime k t := by
  obtain ⟨a,b⟩ := (L.meets _ _).mp h
  obtain ⟨c,d⟩ := (L.meets _ _).mp g
  obtain ⟨e,f⟩ := (L.meets _ _).mp p
  refine ⟨max (L.l i) (max (L.l j) (L.l k)),?_⟩
  unfold atTime
  have := L.lr i
  have := L.lr j
  have := L.lr k
  omega

theorem actual (L : Line X) {s : Finset ι} (h : ∀ i ∈ s, L.atTime i t) :
    ∃ z, ∀ i ∈ s, X.Active i z := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,by simp⟩
  obtain ⟨i,hi,hm⟩ := s.exists_max_image X.start hs
  exact ⟨X.start i,fun j hj => ⟨hm _ hj,((h _ hi).meet (h _ hj)).1⟩⟩

theorem slot (L : Line X) {s : Finset ι} {p : ℚ} (h : ∀ i ∈ s, X.Active i p) :
    ∃ t, ∀ i ∈ s, L.atTime i t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,by simp⟩
  obtain ⟨i,hi,hm⟩ := s.exists_max_image L.l hs
  refine ⟨L.l i,fun j hj => ⟨hm _ hj,((L.meets i j).mp ?_).1⟩⟩
  exact ⟨(h i hi).1.trans_lt (h j hj).2,(h j hj).1.trans_lt (h i hi).2⟩

end Line
end SAP.Quantitative.Owner
