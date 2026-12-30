/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTrials

@[expose] public section

/-!
# Composition of finite trials

The input to each trial consists of its objects, choices, nominal cell
budgets, expansion map and local packing routine. The correctness theorem
below isolates what remains to be established about those data. In
particular, the existence of comparison assignments is a hypothesis.
No assignment is supplied to the executable search.
-/
namespace DSA.Sweep

variable {ι : Type}

/-- Finite data constructed before the sweep, including the procedure for
packing a subset of objects after its destination becomes known. -/
structure Trial (ι : Type) where
  n : ℕ
  m : ℕ
  cap : ℕ
  objects : Instance (Fin n)
  layout : Layout (Fin n) m
  owner : ι → Fin n
  offset : ι → ℚ
  pack : Finset (Fin n) → ℚ → Fin n → ℚ

namespace Trial

variable (T : Trial ι)

/-- Restore the unit of height and provide room for expansion. -/
def factor (ε a τ H : ℚ) : ℚ := (1+4*a)*(1+theta ε)*H*(1+τ)

def execute (ε a τ H : ℚ) : Option (ℚ × (ι → ℚ)) :=
  (assign T.objects (T.layout.rules T.objects) T.cap (List.finRange T.n)).map fun x =>
    (factor ε a τ H * T.layout.height, T.layout.recover x T.pack (factor ε a τ H) T.owner T.offset)

theorem succeeds (ε a τ H : ℚ) :
    (∃ v, T.execute ε a τ H = some v) ↔ ∃ z, T.layout.Admissible T.objects T.cap z := by
  rw [← T.layout.search_iff T.objects T.cap (List.nodup_finRange _) List.mem_finRange]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    unfold execute
    rw [hx]
    exact ⟨_, rfl⟩

/-- Conditions for the recovery part of a trial. These only concern
eligibility, cell sizes, local packing and the original box memberships. -/
structure Ready (X : Instance ι) (ε a τ ρ H : ℚ) : Prop where
  expansion : Expansion X T.objects (factor ε a τ H) T.owner T.offset
  local_pack : SmallPack T.objects a ρ T.pack
  small : ∀ i c d, c ≤ T.cap → T.layout.Legal T.objects i c →
    (T.layout.choice i c).dest = some d → T.objects.height i ≤ ρ * T.layout.budget d
  space : ∀ d, (1+a) * T.layout.budget d ≤ (T.layout.cells d).hi - (T.layout.cells d).lo
  height : T.layout.height ≤ (1+a) * (1+a+128*theta ε)

theorem sound {X : Instance ι} {ε a τ ρ H C : ℚ} {y : ι → ℚ}
    (h : T.Ready X ε a τ ρ H) (hs : T.execute ε a τ H = some (C, y)) :
    X.Fits (fun i => (y i : ℝ)) C ∧ C ≤ factor ε a τ H * ((1+a)*(1+a+128*theta ε)) := by
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨Layout.recover_fits (List.nodup_finRange _) List.mem_finRange
    hx h.local_pack h.small h.space h.expansion, mul_le_mul_of_nonneg_left h.height h.expansion.nonneg⟩

/-- Only the number of feasibility test calls, excluding the cost of the
individual tests and the work of merging duplicate keys. -/
theorem tests_le {K : ℕ} (hk : ∀ t, (T.objects.live t).card ≤ K) :
    T.objects.trials (checkStarts T.objects (T.layout.rules T.objects) T.cap) T.cap
      (T.objects.arrivals (List.finRange T.n)).reverse [] ≤ T.n * (T.cap+1)^K := by
  simpa using assign_trials_le T.objects (T.layout.rules T.objects) T.cap (List.nodup_finRange _) hk

end Trial

variable [Fintype ι] (X : Instance ι)

def search (ε a τ : ℚ) (make : ℚ → Trial ι) : Option (ℚ × (ι → ℚ)) :=
  run X ε fun H => (make H).execute ε a τ H

theorem search_approx_of_comparison {ε a τ ρ : ℚ} (hε : 0 < ε)
    (ha : 0 ≤ a) (hat : a ≤ theta ε) (htau : 0 ≤ τ) (hta : 2*τ ≤ a)
    (make : ℚ → Trial ι)
    (ready : ∀ H, X.peak ≤ H → (make H).Ready X ε a τ ρ H)
    (comparison : ∀ H : ℚ, X.Feasible H →
      ∃ z, (make H).layout.Admissible (make H).objects (make H).cap z) :
    ∃ C y, search X ε a τ make = some (C, y) ∧ X.Approx (1+ε) (fun i => (y i : ℝ)) C :=
  run_approx X hε ha hat htau hta
    (fun H hH => ((make H).succeeds ε a τ H).mpr (comparison H hH))
    (fun H _ _ hH hs => (make H).sound (ready H hH) hs)

end DSA.Sweep
