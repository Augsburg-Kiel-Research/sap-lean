/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerOrdering

@[expose] public section

/-!
# The gap reduction from a list of four-query tests to uniform SAP

The theorems below concern the reduction after the initial padding of
the test list. They do not assume any restrictions on the SAP comparison
addresses. The hardness of distinguishing the two list promises and the
machine-level running time of the reduction are separate questions.
-/

namespace SAP.Lower.Tests

variable {n₀ m₀ n D P : ℕ} {ξ ρ : ℚ} (T : Tests n₀ m₀)

theorem storage_gap (h : Replication n₀ n D P ξ) :
    ∃ G : Gadget n (m₀*D) P, G.D = D ∧
      (T.Yes ξ → ∃ s, G.scaled.Feasible s ∧ (b+t-2*ξ)*n*profitScale ≤ G.scaled.value s) ∧
      (T.No ξ D → ∀ s, G.scaled.Feasible s → G.scaled.value s ≤ (b+f+2*ξ)*n*profitScale) := by
  obtain ⟨G,he,⟨C⟩⟩ := T.construct h
  have hr : Replication n₀ n G.D P ξ := by rw [he];exact h
  have hξ : 0 ≤ ξ := by
    by_contra! hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le (show (0 : ℚ) ≤ n₀ by positivity)
    linarith [h.large]
  refine ⟨G,he,?_,?_⟩
  · intro hy
    obtain ⟨R,hw⟩ := C.yes_runs hr hy
    exact R.completeness hr hw
  · intro hno s hs
    exact G.soundness hr hξ C.batches C.batch_size (C.no_promise hr (by rw [he];exact hno)) hs

/-- A single storage instance for the list suffices for every separating
factor. Test the returned profit against the same threshold for all of them. -/
theorem reduction (h : Replication n₀ n D P ξ) :
    ∃ G : Gadget n (m₀*D) P, G.D = D ∧
    ∀ ρ, 1 ≤ ρ → Separates ρ ξ →
    ∀ s y, G.scaled.Approx ρ s y →
      (T.Yes ξ → (b+f+2*ξ)*n*profitScale < G.scaled.value s) ∧
      (T.No ξ D → G.scaled.value s ≤ (b+f+2*ξ)*n*profitScale) := by
  obtain ⟨G,he,hy,hn⟩ := T.storage_gap h
  refine ⟨G,he,?_⟩
  intro ρ hρ hs s y ha
  constructor
  · intro ht
    obtain ⟨a,hfeas,hv⟩ := hy ht
    have hu := hv.trans (ha.2 _ hfeas)
    have hl := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs.2.2 h.total_pos)
      (show (0 : ℚ) < profitScale by norm_num [profitScale])
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ ρ by linarith)]
  · exact fun hno => hn hno s ⟨_,ha.1⟩

theorem reduction_168 (h : Replication n₀ n D P (1/1000000)) :
    ∃ G : Gadget n (m₀*D) P, G.D = D ∧
    ∀ s y, G.scaled.Approx (168/167) s y →
      (T.Yes (1/1000000) → (b+f+2/1000000)*n*profitScale < G.scaled.value s) ∧
      (T.No (1/1000000) D → G.scaled.value s ≤ (b+f+2/1000000)*n*profitScale) := by
  obtain ⟨G,he,ha⟩ := T.reduction h
  refine ⟨G,he,?_⟩
  rw [show (2/1000000 : ℚ) = 2*(1/1000000) by norm_num]
  exact ha (168/167) (by norm_num) separates_168

end SAP.Lower.Tests
