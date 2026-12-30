/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepMake
public import SAP.CellsSweepSample

@[expose] public section

/-! Restrict a fractional comparison to a time window by retaining exactly the tasks with both endpoints inside it. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

variable {ι : Type} {X : Instance ι} {m : ℕ} [Fintype ι]

open Tiny.Layer (contained credit)

theorem byWindow {k : ℕ} (T : Schedule X m) {width : Fin k → ℚ} {u : ι → Fin k → ℚ}
    {p : ι → ℚ} {η : ℚ} (h : Fractional X width η u)
    (he : ∀ i, p i = ∑ c, X.profit i * u i c) (l v : ℕ) :
    ∃ z, Fractional X width η z ∧ credit T p l v = fractionalValue X z ∧
      ∀ i c, 0 < z i c → contained T l v i ∧ 0 < u i c := by
  let z := fun i c => if contained T l v i then u i c else 0
  have hh (i) (c) (hz : 0 < z i c) : contained T l v i ∧ 0 < u i c := by
    unfold z at hz
    split at hz
    · exact ⟨‹_›,hz⟩
    contradiction
  have hu (i) (c) : z i c ≤ u i c := by
    unfold z
    split
    · exact le_rfl
    exact h.nonneg _ _
  refine ⟨z,⟨h.positive,fun i c => ite_nonneg (h.nonneg _ _) le_rfl,?_,
    fun i c hi => h.small _ _ (hh _ _ hi).2,?_⟩,?_,hh⟩
  · intro i
    exact (sum_le_sum (fun c _ => hu i c)).trans (h.unit i)
  · intro c t
    apply le_trans _ (h.load c t)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu _ _) ?_
    unfold demand
    split
    · exact (X.pos _).le
    exact le_rfl
  apply sum_congr rfl
  intro i _
  by_cases hi : contained T l v i
  · simpa [hi,z] using he i
  simp [hi,z]

end Scene
end SAP.Quantitative.Saturation
