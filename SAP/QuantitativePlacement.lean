/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeConflicts

@[expose] public section

/-!
# Feasible profile placements for tall relative heights

Placing a selected body with bottom at capacity minus its lifetime
minimum uses a finite list of potential addresses. Each witness also
bounds the heights of all simultaneous comparison tasks.
-/
namespace SAP.Quantitative.Rows.Profile
open Finset

variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (rows : Answer ι)

def base (i : ι) := X.capacity - width X rows i

variable {X rows} {a : Answer ι} {s u : Finset ι}

omit [LinearOrder ι] in
theorem placed (h : Load X rows u)
    (hi : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬ Charge X rows i j) :
    X.Fits u (fun i => (base X rows i:ℝ)) := by
  constructor
  · intro i _
    exact Rat.cast_nonneg.mpr (sub_nonneg.mpr (Bands.width_upper X rows i))
  · intro i hi
    rw [← Rat.cast_add,Rat.cast_le,base]
    linarith only [h.height hi]
  · intro i hm j hn ne ht
    have hc : ¬ Conflict X rows i j := fun hh =>
      hh.charged.elim (hi i hm j hn ne) (hi j hn i hm ne.symm)
    rw [← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le]
    unfold base
    by_contra! hbad
    exact hc ⟨ne,ht,by unfold slackLeft; linarith,by unfold slackLeft; linarith⟩

theorem comparison (h : Load X rows s) (ha : X.Valid a)
    (ho : Bands.Offered X rows a s)
    (hh : ∀ i ∈ s, width X rows i < 4*X.height i) :
    ∃ u ⊆ s, X.Valid (Cells.combine a u (base X rows)) ∧
      X.value s ≤ 23*X.value u ∧
      X.value (Cells.combine a u (base X rows)).tasks = X.value a.tasks + X.value u ∧
      ∀ i ∈ u, ∀ j ∈ s, X.Active j (witness X rows i) → X.height j < 4*X.height i := by
  obtain ⟨u,hu,hv,hi⟩ := Sparse.independent (Charge X rows) X (fun _ hm => degree h hh hm)
  have hc := placed (h.restrict hu) hi
  have he : ∀ i ∈ u, ∃ c, Cells.Free X (base X rows) X.height a i c ∧
      base X rows c ≤ base X rows i ∧
      base X rows i + X.height i ≤ base X rows c + X.height c := by
    intro i hm
    exact ⟨i,⟨disjoint_right.mp ho.1 (hu hm),
      fun j hj ht => Or.inr (ho.2 i (hu hm) j hj ht)⟩,le_rfl,le_rfl⟩
  obtain ⟨hx,hy⟩ := Cells.combine_valid ha hc he
  refine ⟨u,hu,hx,by norm_num at hv; exact hv,hy,?_⟩
  intro i hm j hn ht
  have h₁ : X.height j ≤ ∑ z ∈ s.filter (fun z => X.Active z (witness X rows i)), X.height z :=
    single_le_sum (f := X.height) (fun j _ => (X.pos j).le) (mem_filter.mpr ⟨hn,ht⟩)
  exact (h₁.trans (h _)).trans_lt ((witness_eq X rows i).trans_lt (hh i (hu hm)))

end SAP.Quantitative.Rows.Profile
