/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Encoding

@[expose] public section

/-!
# Computing the peak on binary records

A quadratic scan is enough for the polynomial version. Contributions are
summed over the list, so even perfectly identical rows are counted with
their full multiplicity.
-/
namespace DSA.Machine

def contribution (t : ℚ) (r : Row) : ℚ :=
  if r.1 ≤ t then (if t < r.2.1 then r.2.2 else 0) else 0

def loadAt (xs : List Row) (t : ℚ) : ℚ := (xs.map (contribution t)).sum

def peak (xs : List Row) : ℚ := (xs.map fun r => loadAt xs r.1).foldl max 0

variable {n : ℕ} (X : Instance (Fin n))

theorem rows_eq : rows X =
    (List.finRange n).map fun i => (X.start i, X.stop i, X.height i) := by
  rw [List.finRange, List.map_ofFn]
  rfl

theorem loadAt_eq (t : ℚ) : loadAt (rows X) t = X.load t := by
  rw [loadAt, rows_eq, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange n),
    Instance.load, Instance.live, Finset.sum_filter]
  have hu : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [hu]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, contribution, Instance.Active]
  split <;> simp_all

theorem fold_max_le (xs : List ℚ) (z u : ℚ) :
    xs.foldl max z ≤ u ↔ z ≤ u ∧ ∀ x ∈ xs, x ≤ u := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih => simp [ih,max_le_iff,and_assoc]

theorem peak_eq : peak (rows X) = X.peak := by
  have eq (z : ℚ) : peak (rows X) ≤ z ↔ 0 ≤ z ∧ ∀ i, X.load (X.start i) ≤ z := by
    rw [peak, fold_max_le, rows_eq, List.map_map]
    simp only [List.forall_mem_map, Function.comp_apply, ← rows_eq X, loadAt_eq,
      List.mem_finRange, forall_const]
  apply le_antisymm
  · exact (eq _).mpr ⟨X.peak_nonneg, fun _ => X.load_le_peak _⟩
  · obtain ⟨hz,hi⟩ := (eq _).mp le_rfl
    apply X.peak_le
    intro t
    rcases X.load_le_at_start t with h | ⟨i,h⟩
    · exact h.le.trans hz
    · exact h.trans (hi i)

end DSA.Machine
