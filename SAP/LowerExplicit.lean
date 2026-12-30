/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerSourceSize

@[expose] public section

/-! # An explicit map and a rational decision test for the game promises

For fixed separation parameters the construction and decision test are
computable Lean functions. Their correctness is independent of the model
of computation. The cardinality bound here concerns the number of tasks
produced and is not a running-time bound.
-/

namespace SAP.Lower.Game

variable {e u v l : ℕ} (G : Table e u v l) (s k : ℕ)
    [NeZero e] [NeZero s] [NeZero k]

def test (ξ : ℚ) (z : Finset (G.Task s k)) : Bool :=
  decide (G.cutoff s k ξ < (G.storage s k).value z)

theorem decide_promises {ξ ρ : ℚ} (hρ : 1 ≤ ρ) (hs : Separates ρ ξ)
    (h : Replication (G.padded s k) (G.nCells s k) ((G.padded s k)^2) (G.nBlocks s k) ξ)
    (z : Finset (G.Task s k)) (hz : (G.storage s k).Feasible z)
    (ha : ∀ a, (G.storage s k).Feasible a →
      (G.storage s k).value a ≤ ρ*(G.storage s k).value z) :
    ((G.list e s).Yes ξ → G.test s k ξ z = true) ∧
    ((G.list e s).FullNo ξ → G.test s k ξ z = false) := by
  obtain ⟨hl,hu⟩ := G.storage_promises s k h
  constructor
  · intro hy
    obtain ⟨a,hfeas,hv⟩ := hl hy
    have hr := hv.trans (ha _ hfeas)
    have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs.2.2 h.total_pos)
      (show (0 : ℚ) < profitScale by norm_num [profitScale])
    apply decide_eq_true
    unfold cutoff
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ ρ by linarith)]
  · intro hn
    exact decide_eq_false (not_lt.mpr (hu hn z hz))

/-- The gap implication for a fixed explicit transformation. An arbitrary
feasible selection counts as a valid output if its profit meets the
approximation inequality against every real-address packing. -/
def Explicit (ρ ξ : ℚ) : Prop :=
  ∃ (s k : ℕ) (α : ℚ) (β : ℝ), 0 < s ∧ 0 < k ∧ 0 < α ∧ 0 < β ∧
  ∀ [NeZero s] [NeZero k] {e u v l : ℕ} [NeZero e] [NeZero l] (G : Table e u v l),
    Restricted (G.storage s k) ∧ Fintype.card (G.Task s k) ≤ coefficient l s k * e^12 ∧
    ∀ z, (G.storage s k).Feasible z →
      (∀ a, (G.storage s k).Feasible a → (G.storage s k).value a ≤ ρ*(G.storage s k).value z) →
      (G.High α → G.test s k ξ z = true) ∧ (G.Low β → G.test s k ξ z = false)

theorem explicit_of_separation {ρ ξ : ℚ} (hρ : 1 ≤ ρ) (hs : Separates ρ ξ) :
    Explicit ρ ξ := by
  obtain ⟨s,α,β,hp,ha,hb,hT⟩ := list_promises hs.1 hs.2.1
  obtain ⟨k,hk⟩ := Tests.padding_parameter hs.1
  have hk' : 0 < k := by
    have hh := (hk 1 (by decide)).positive
    omega
  refine ⟨s,k,α,β,hp,hk',ha,hb,?_⟩
  intro _ _ e u v l _ _ G
  refine ⟨G.restricted s k,G.task_count s k,?_⟩
  intro z hz happrox
  have hh := hk _ (G.questions_pos s)
  obtain ⟨hy,hn⟩ := G.decide_promises s k hρ hs hh z hz happrox
  obtain ⟨hy',hn'⟩ := hT G e G.table_degree
  exact ⟨hy ∘ hy',hn ∘ hn'⟩

theorem explicit_reduction {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819) :
    ∃ ξ, Separates ρ ξ ∧ Explicit ρ ξ := by
  obtain ⟨ξ,hs⟩ := separates_below hρ hr
  exact ⟨ξ,hs,explicit_of_separation hρ hs⟩

theorem explicit_168 : Explicit (168/167) (1/1000000) :=
  explicit_of_separation (by norm_num) separates_168

end SAP.Lower.Game
