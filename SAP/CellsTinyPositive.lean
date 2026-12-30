/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyRows

@[expose] public section

/-! The result after all groups of strictly positive marks. -/
namespace SAP.Tiny.Layer
open Cells Finset
open Quantitative.Cutoff (e η n)

variable {ι : Type} (P : Classes ι) {m : ℕ} (T : Schedule P.X m)
    (a : ℕ) (w : ι → ℚ) [DecidableEq ι] [Fintype ι]

def posMarks := P.H.filter fun j => 0 < P.residual j
def zeroMarks := P.H.filter fun j => ¬0 < P.residual j

def contribution (i : ι) := w i + cash P.X (posMarks P) i + factor * cash P.X (kept P a) i

omit [DecidableEq ι] [Fintype ι] in
theorem room_span {i : ι} (hi : i ∈ kept P a) :
    -(span T a : ℤ) ≤ group a (level (P.room i)) ∧
      group a (level (P.room i)) < (span T a : ℤ)+1 := by
  obtain ⟨j,_,hj⟩ := P.witness (mem_filter.mp (mem_filter.mp hi).1).1
  rw [← hj]
  exact span_bound T a j

omit [Fintype ι] in
theorem target_above : target P a (span T a+1) w = w := by
  have hm : marksFrom P a (span T a+1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (span_bound T a i).2.not_ge (mem_filter.mp hi).2.2
  have he : extrasFrom P a (span T a+1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (room_span P T a (mem_filter.mp hi).1).2.not_ge (mem_filter.mp hi).2
  ext i
  simp [target,hm,he,cash]

omit [Fintype ι] in
theorem target_below : target P a (-(span T a:ℤ)) w = contribution P a w := by
  have hm : marksFrom P a (-(span T a:ℤ)) = posMarks P := by
    ext i
    exact (mem_filter.trans (by
      simp only [posMarks,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(span_bound T a i).1⟩⟩))
  have he : extrasFrom P a (-(span T a:ℤ)) = kept P a :=
    filter_true_of_mem fun _ hi => (room_span P T a hi).1
  ext i
  rw [target,hm,he,contribution]

variable {P T a w} {y : ι → ℝ} {z : ι → Choice} {base : Table ι}

theorem positive_credit (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ ≤ 1/2^2000)
    (hz : Divided P z y) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hb : ∀ h, Sound T P.r a h base)
    (hc : ∀ l u, l ≤ u → u ≤ m → credit T w l u ≤ P.X.value (base l u).tasks)
    (l u : ℕ) (hl : l ≤ u) (hu : u ≤ m) (h₁ : clean P T l) (h₂ : clean P T u) :
    credit T (contribution P a w) l u ≤
      P.X.value (positiveTable T P.r hr a base l u).tasks := by
  have h : covers P T a (span T a + 1) w base := by
    intro l u hl hu _ _
    rw [target_above]
    exact hc _ _ hl hu
  rw [← target_below P T a w]
  exact roll_covers hy hr ht hz ha hw hb h _ _ (by omega) l u hl hu h₁ h₂

end SAP.Tiny.Layer
