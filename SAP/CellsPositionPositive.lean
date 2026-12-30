/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionRows

@[expose] public section

/-! The result after all groups of strictly positive marks. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny (group)
open Tiny.Layer (Table room contained credit clean boundary cache read cash posMarks)
open Quantitative.Cutoff (e η n σ)

variable {ι : Type} (P : Classes ι) (V : Finset ι) {m : ℕ} (T : Schedule P.X m)
    (a : ℕ) (w : ι → ℚ) [DecidableEq ι] [Fintype ι]

def contribution (i : ι) := w i + cash P.X (posMarks P) i + factor * cash P.X (kept P V a) i

omit [DecidableEq ι] [Fintype ι] in
theorem room_span (hV : V ⊆ P.near) {i : ι} (hi : i ∈ kept P V a) :
    -(span T a : ℤ) ≤ group a (bucket (P.room i)) ∧
      group a (bucket (P.room i)) < (span T a : ℤ)+1 := by
  obtain ⟨j,_,hj⟩ := P.witness (hV (mem_filter.mp hi).1)
  rw [← hj]
  exact span_bound T a j

omit [Fintype ι] in
theorem target_above (hV : V ⊆ P.near) : target P V a (span T a+1) w = w := by
  have hm : marksFrom P a (span T a+1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (span_bound T a i).2.not_ge (mem_filter.mp hi).2.2
  have he : extrasFrom P V a (span T a+1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (room_span P V T a hV (mem_filter.mp hi).1).2.not_ge (mem_filter.mp hi).2
  ext i
  simp [target,hm,he,cash]

omit [Fintype ι] in
theorem target_below (hV : V ⊆ P.near) : target P V a (-(span T a:ℤ)) w = contribution P V a w := by
  have hm : marksFrom P a (-(span T a:ℤ)) = posMarks P := by
    ext i
    exact (mem_filter.trans (by
      simp only [posMarks,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(span_bound T a i).1⟩⟩))
  have he : extrasFrom P V a (-(span T a:ℤ)) = kept P V a :=
    filter_true_of_mem fun _ hi => (room_span P V T a hV hi).1
  ext i
  rw [target,hm,he,contribution]

variable {P V T a w} {A : Plan} {D : ι → Bool} {y : ι → ℝ} {z : ι → Choice} {base : Table ι}

theorem positive_credit (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ = σ)
    (hz : Divided P z y) (hs : Sides P y D) (hv : Eligible P V A y D) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hb : ∀ h, Sound T P.r a A h base)
    (hc : ∀ l u, l ≤ u → u ≤ m → credit T w l u ≤ P.X.value (base l u).tasks)
    (l u : ℕ) (hl : l ≤ u) (hu : u ≤ m) (h₁ : clean P T l) (h₂ : clean P T u) :
    credit T (contribution P V a w) l u ≤
      P.X.value (positiveTable T P.r hr a A base l u).tasks := by
  have h : covers P V T a (span T a + 1) w base := by
    intro l u hl hu _ _
    rw [target_above P V T a w hv.sub]
    exact hc _ _ hl hu
  rw [← target_below P V T a w hv.sub]
  exact roll_covers hy hr ht hz hs hv ha hw hb h _ _ (by omega) l u hl hu h₁ h₂

end SAP.Position.Layer
