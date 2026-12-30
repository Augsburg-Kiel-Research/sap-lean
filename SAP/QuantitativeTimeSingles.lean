/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFixed

@[expose] public section

/-!
# Empty and one-body comparisons on the time path
-/
namespace SAP.Quantitative.Trim.Time
open Finset Tile Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (all : Finset ι)

def requests : List (Answer ι) :=
  ⟨∅,fun _ => 0⟩ :: (all.sort (· ≤ ·)).flatMap fun i =>
    (Scene.points X).map fun z => ⟨{i},fun _ => z⟩

def singles :=
  ((requests X all).flatMap (trials X all)).filter (fun t => decide (Sound X t))

theorem singles_sound : ∀ t ∈ singles X all, Sound X t :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

variable {X all} {a : Answer ι} {l r : ℚ} {i : ι} {u : Answer ι}

theorem request (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (h : l < r)
    (hu : u ∈ requests X all) (hs : u.tasks ⊆ inner X all l r)
    (hw : Windows.InWindows X (lower X a) (upper X a) u.tasks (fun i => u.addr i)) :
    ∃ b ∈ singles X all, (course X).src b = node X a l ∧
      (course X).dst b = node X a r ∧
      X.value (born X a.tasks l r) + X.value u.tasks ≤ Tile.pay X b := by
  obtain ⟨b,hb,hv,hl',hr',hp⟩ := trial_bound ha hd hl hr h hs hw
  exact ⟨b,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,hu,hb⟩,decide_eq_true hv⟩,hl',hr',hp⟩

theorem no_request (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (h : l < r) :
    ∃ b ∈ singles X all, (course X).src b = node X a l ∧
      (course X).dst b = node X a r ∧ X.value (born X a.tasks l r) ≤ Tile.pay X b := by
  obtain ⟨b,hb,hl',hr',hp⟩ := request ha hd hl hr h
    (u := ⟨∅,fun _ => 0⟩) List.mem_cons_self (empty_subset _) ⟨by simpa using X.empty,by simp⟩
  exact ⟨b,hb,hl',hr',by simpa [Instance.value] using hp⟩

theorem one_request (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (h : l < r)
    (hi : i ∈ inner X all l r) (hw : lower X a i + X.height i ≤ upper X a i) :
    ∃ b ∈ singles X all, (course X).src b = node X a l ∧
      (course X).dst b = node X a r ∧ X.value (born X a.tasks l r) + X.profit i ≤ Tile.pay X b := by
  let u : Answer ι := ⟨{i},fun _ => lower X a i⟩
  have hu : u ∈ requests X all :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,(mem_sort _).mpr (mem_filter.mp hi).1,
      List.mem_map.mpr ⟨_,Scene.lower_mem X a i,rfl⟩⟩)
  have he : Windows.InWindows X (lower X a) (upper X a) u.tasks (fun j => u.addr j) := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · exact fun _ _ => Rat.cast_nonneg.mpr (limits _ _ _).1
    · intro j hj
      rw [mem_singleton.mp hj,← Rat.cast_add]
      exact Rat.cast_le.mpr (hw.trans (limits _ _ _).2)
    · intro j hj k hk ne
      exact (ne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)).elim
    · intro j hj
      rw [mem_singleton.mp hj,← Rat.cast_add]
      exact ⟨le_rfl,Rat.cast_le.mpr hw⟩
  obtain ⟨b,hb,hl',hr',hp⟩ := request ha hd hl hr h hu (singleton_subset_iff.mpr hi) he
  exact ⟨b,hb,hl',hr',by simpa [u,Instance.value] using hp⟩

end SAP.Quantitative.Trim.Time
