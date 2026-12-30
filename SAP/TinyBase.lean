/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.GapMarks

@[expose] public section

/-! Composition at the original capacity. A selected cell task has a
mark and hence cannot be one of the gap tasks, even if the corresponding
gap packing chose different labels from the comparison. -/
namespace SAP.Tiny
open Finset Cells
variable {ι : Type} [DecidableEq ι] [Fintype ι] (P : Classes ι) (z : ι → Choice)

def stem : Answer ι :=
  ⟨P.H,fun j => trial.split (P.residual j) (z j)⟩

def base (b : Answer ι) := combine (stem P z) b.tasks b.addr

variable {P z} {y : ι → ℝ} {w : ℚ} {b : Answer ι} {i : ι} {p : Place}

omit [Fintype ι] [DecidableEq ι] in
theorem stem_valid (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hz : Divided P z y) : P.X.Valid (stem P z) := by
  have room (j) (hj : j ∈ P.H) : 0 ≤ P.residual j :=
    sub_nonneg.mpr (hy.height _ (Classes.mem_tall hj).1)
  have cost (j) (hj : j ∈ P.H) := div_nonneg
    (mul_nonneg trial.pos.le (room j hj)) (by norm_num : (0:ℚ) ≤ 2)
  constructor
  · intro j hj
    exact Rat.cast_nonneg.mpr ((cost j hj).trans (hz.allowed j hj).1)
  · intro j hj
    have hu := (cost j hj).trans (hz.allowed j hj).2
    have hb : (stem P z).addr j + P.X.height j ≤ P.X.capacity := by
      unfold stem
      unfold Classes.residual at hu ⊢
      simp only
      linarith
    exact_mod_cast hb
  · intro j hj l hl ne hm
    exact (Classes.tall_separated hy hr hj hl ne hm).elim

omit [DecidableEq ι] in
theorem avoids_tall (hb : Gap.Inside P.X (Gap.clear P.X P.H univ) w b) (hi : i ∈ b.tasks) :
    ¬ (P.marks i).Nonempty := (mem_filter.mp (hb.sub hi)).2

theorem base_valid (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hz : Divided P z y) (hb : Gap.Inside P.X (Gap.clear P.X P.H univ) w b) :
    P.X.Valid (base P z b) ∧ P.X.value (base P z b).tasks =
      P.X.value P.H + P.X.value b.tasks := by
  apply combine_valid (κ := ι) (lo := b.addr) (w := P.X.height) (stem_valid hy hr hz) hb.valid
  intro i hi
  have hn := avoids_tall hb hi
  refine ⟨i,⟨?_,?_⟩,le_rfl,le_rfl⟩
  · exact fun h => hn ⟨i,mem_filter.mpr ⟨h,P.X.valid i,P.X.valid i⟩⟩
  · exact fun j hj hm => (hn ⟨j,mem_filter.mpr ⟨hj,hm⟩⟩).elim

theorem free (hb : Gap.Inside P.X (Gap.clear P.X P.H univ) w b) (hw : P.r ≤ w)
    (hr : 2*P.r < P.X.capacity) (hi : i ∈ P.S) (hf : FitsPath P z i p) :
    Free P.X (lo P.X.capacity) width (base P z b) i p := by
  have hn := (mem_filter.mp hi).1
  have ha := (mem_filter.mp hn).2
  have hs : i ∈ P.rest := (mem_filter.mp (mem_filter.mp hn).1).1
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact Classes.distinct hs h rfl
    · exact avoids_tall hb h ha
  · intro j hj hm
    by_cases ht : j ∈ P.H
    · have h : (base P z b).addr j = trial.split (P.residual j) (z j) := by
        simp [base,combine,stem,ht]
      rw [h]
      exact protects (hf.2 j (mem_filter.mpr ⟨ht,hm⟩))
    · have h : (base P z b).addr j = b.addr j := by simp [base,combine,stem,ht]
      have h' := hb.range j ((mem_union.mp hj).resolve_left ht)
      rw [h]
      rcases (stored hr.le hf.1).2.2 with he | he
      · exact .inl (he.trans (hw.trans h'.1))
      · exact .inr (h'.2.trans ((sub_le_sub_left hw _).trans he))

end SAP.Tiny
