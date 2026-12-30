/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSmall
public import DSA.SweepSearch

@[expose] public section

namespace DSA.Box
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι)

/-- Convert a destination load test to the exact list used in boxing. -/
theorem amount_finset (s : Finset ι) (t : ℚ) :
    amount X s.toList t = ∑ i ∈ X.live t, if i ∈ s then X.height i else 0 := by
  rw [amount, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
    ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext i
  simp [and_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- Fill any one destination meeting the size test. This bound is valid for
the overflow destination as well, even when the active set is empty. -/
theorem place_subset {a C : ℚ} (ha : 0 < a) (h1 : a ≤ 1) (s : Finset ι)
    (hC : 0 ≤ C) (hl : ∀ t, amount X s.toList t ≤ C)
    (hx : ∀ i ∈ s, X.height i ≤ rho a * C) :
    ∃ y, Inside X ((1+a)*C) s.toList y := by
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have hh := (X.pos i).trans_le (hx i hi)
    have hp : 8 ≤ order a := (show 8 ≤ 32 by omega).trans (order_ge ha h1)
    obtain ⟨gs,hg,hload⟩ := pointwise (X := X) (xs := s.toList) hp hh
      (fun j hj => hx j (mem_toList.mp hj))
    have hp0 : 0 < order a := by omega
    apply hg.place (by unfold block; positivity) (by positivity)
    intro t
    apply (hload t).trans
    apply le_trans _ (power_bound ha h1 hC)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hl t) (by positivity)) _
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨fun _ => 0, by constructor <;> simp⟩

/-- Existence of a single choice of offsets for every subset and capacity.
This application of choice is for the comparison argument only. -/
theorem smallPack_exists {a : ℚ} (ha : 0 < a) (h1 : a ≤ 1) :
    ∃ pack, Sweep.SmallPack X a (rho a) pack := by
  classical
  have aux (s : Finset ι) (C : ℚ) : ∃ y, 0 ≤ C →
      (∀ t, amount X s.toList t ≤ C) →
      (∀ i ∈ s, X.height i ≤ rho a * C) → Inside X ((1+a)*C) s.toList y := by
    by_cases h : 0 ≤ C ∧ (∀ t, amount X s.toList t ≤ C) ∧ (∀ i ∈ s, X.height i ≤ rho a * C)
    · obtain ⟨y,hy⟩ := place_subset X ha h1 s h.1 h.2.1 h.2.2
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨fun _ => 0, fun hC hl hx => (h ⟨hC,hl,hx⟩).elim⟩
  choose pack hp using aux
  refine ⟨pack, ?_⟩
  intro s C hC hl hx
  have hy := hp s C hC (fun t => (amount_finset X s t).le.trans (hl t)) hx
  exact ⟨fun i hi => ⟨hy.bottom i (mem_toList.mpr hi), hy.top i (mem_toList.mpr hi)⟩,
    fun i hi j hj => hy.sep i (mem_toList.mpr hi) j (mem_toList.mpr hj)⟩

end DSA.Box
